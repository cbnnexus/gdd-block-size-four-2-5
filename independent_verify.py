#!/usr/bin/env python3
"""
Independent verifier for 4-GDDs of type 2^t 5^s (Abel, Britz, Bunjamin & Combe,
J. Combin. Des. 30 (2022), 367-383, Theorem 5.1; arXiv:2109.11221v2 p. 11).

Written from scratch directly from the mathematical definition of an index-one
4-GDD, using only the Python standard library and without importing finder code.
All checks raise VerificationError explicitly (no assert-based checks), so
behavior is identical under `python` and `python -O`.

Checks performed:
  1. Exact Theorem 5.1 case list, necessary-condition equivalence audit, and
     block/pair totals (10,702 blocks; 66,491 pairs: 64,212 cross, 2,279 within).
  2. Direct definition audit of every schedule in schedules.json:
       - strict integer partition of {0, ..., v-1} into t pairs and s 5-tuples
       - 4 distinct points from 4 distinct teams per block; no duplicate blocks
       - exact point degrees (v - |G(x)|) / 3 and link-triple partition check
       - exhaustive direct check of every unordered pair (0 within, 1 across)
       - recovery of teams purely from missing-pair cliques
  3. Independent deterministic replay from recipes.json:
       - strict disjoint-cycle generators, full subgroup closure, exact order
       - orbit development, strict disjointness across bases and parts
       - pair-orbit invariance and exact q*L = |P| orbit-cover check per part
       - exact set equality with schedules.json
       - boundary (H, h, m), outer/inner pair-partition check, worked (4,12)
         example check, shared (25,9)/(15,13) outer check, and THEOREM.md table audit
  4. Positive relabeling controls (5 random permutations per case = 85 tests)
     and adversarial corruption tests (11 per case = 187 tests, including
     degree- and team-profile-preserving teammate swaps and 3-block degree-
     preserving rotations), asserting 100% acceptance / 100% rejection.
  5. Independent exhaustive proof/check of the (6, 1) exclusion via MRV exact
     cover over all parallel classes of K_{2,2,2,2,2,2}, calibrated against two
     positive controls (4-GDDs of types 1^9 4^1 and 3^4, each explicitly built
     and verified from the definition) and one negative control (type 2^4).
"""

from __future__ import annotations

import copy
import json
import pathlib
import random
import re
import sys
import time
from collections import Counter, deque
from typing import Dict, List, Optional, Sequence, Set, Tuple

# Exact 17 possible exceptions from Abel, Britz, Bunjamin & Combe (2022), Theorem 5.1,
# paired with their required block counts (4*C(t,2) + 10*t*s + 25*C(s,2)) / 6.
THEOREM_5_1_CASES: List[Tuple[int, int, int]] = [
    (4, 12, 359),
    (23, 5, 402),
    (13, 9, 397),
    (3, 13, 392),
    (29, 5, 554),
    (23, 8, 592),
    (22, 9, 634),
    (12, 13, 629),
    (2, 17, 624),
    (26, 8, 680),
    (16, 12, 675),
    (6, 16, 670),
    (25, 9, 725),
    (15, 13, 720),
    (5, 17, 715),
    (11, 17, 915),
    (4, 21, 1019),
]


class VerificationError(Exception):
    """Raised when a schedule, recipe, table, or control check fails."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def is_strict_int(x: object) -> bool:
    return type(x) is int


def load_json_no_dup_keys(path: pathlib.Path) -> dict:
    def hook(pairs: List[Tuple[str, object]]) -> dict:
        out = {}
        for k, v in pairs:
            if k in out:
                raise VerificationError(f"Duplicate JSON key {k!r} in {path.name}")
            out[k] = v
        return out

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=hook)


def expected_counts_general(group_sizes: Sequence[int]) -> Tuple[int, int, int, int]:
    """Return (v, expected_blocks, cross_pairs, within_pairs) for arbitrary group sizes."""
    v = sum(group_sizes)
    within = sum(g * (g - 1) // 2 for g in group_sizes)
    total = v * (v - 1) // 2
    cross = total - within
    must(cross % 6 == 0, f"Cross pairs {cross} not divisible by 6 for sizes {group_sizes}")
    return v, cross // 6, cross, within


def check_4gdd_general(
    expected_size_counts: Dict[int, int],
    teams: Sequence[Sequence[int]],
    blocks: Sequence[Sequence[int]],
) -> Dict[str, int]:
    """
    Verify directly from the mathematical definition that (X, teams, blocks) is
    an index-one 4-GDD whose multiset of group sizes matches expected_size_counts.
    """
    group_sizes: List[int] = []
    for sz, mult in sorted(expected_size_counts.items()):
        group_sizes.extend([sz] * mult)
    v, exp_b, exp_cross, exp_within = expected_counts_general(group_sizes)

    must(isinstance(teams, (list, tuple)) and len(teams) == len(group_sizes),
         f"Expected {len(group_sizes)} teams, got {len(teams) if isinstance(teams, (list, tuple)) else type(teams)}")

    team_of = [-1] * v
    team_size = [0] * v
    size_hist: Counter[int] = Counter()
    declared_team_sets: Set[frozenset[int]] = set()

    for tid, team in enumerate(teams):
        must(isinstance(team, (list, tuple)) and len(team) > 0, f"Invalid team {tid}")
        sz = len(team)
        must(sz in expected_size_counts, f"Team {tid} has unexpected size {sz}")
        size_hist[sz] += 1
        pts_in_team: Set[int] = set()
        for pt in team:
            must(is_strict_int(pt) and 0 <= pt < v, f"Team {tid} has invalid point {pt!r}")
            must(pt not in pts_in_team, f"Team {tid} repeats point {pt}")
            must(team_of[pt] == -1, f"Point {pt} appears in multiple teams ({team_of[pt]} and {tid})")
            pts_in_team.add(pt)
            team_of[pt] = tid
            team_size[pt] = sz
        declared_team_sets.add(frozenset(pts_in_team))

    must(dict(size_hist) == {k: val for k, val in expected_size_counts.items() if val > 0},
         f"Team size multiset mismatch: got {dict(size_hist)}, expected {expected_size_counts}")
    must(all(tid != -1 for tid in team_of), "Teams do not cover all points 0..v-1")

    must(isinstance(blocks, (list, tuple)) and len(blocks) == exp_b,
         f"Expected {exp_b} blocks, got {len(blocks) if isinstance(blocks, (list, tuple)) else type(blocks)}")

    seen_blocks: Set[Tuple[int, int, int, int]] = set()
    degree = [0] * v
    pair_count = [[0] * v for _ in range(v)]
    link_neighbors: List[List[int]] = [[] for _ in range(v)]

    for bid, blk in enumerate(blocks):
        must(isinstance(blk, (list, tuple)) and len(blk) == 4, f"Block {bid} does not have length 4")
        for pt in blk:
            must(is_strict_int(pt) and 0 <= pt < v, f"Block {bid} has invalid point {pt!r}")
        canon = tuple(sorted(blk))
        must(len(set(canon)) == 4, f"Block {bid} has repeated point: {blk}")
        must(canon not in seen_blocks, f"Duplicate block {canon}")
        seen_blocks.add(canon)

        b_teams = {team_of[pt] for pt in canon}
        must(len(b_teams) == 4, f"Block {bid} ({canon}) hits the same team more than once")

        a, b, c, d = canon
        for pt in canon:
            degree[pt] += 1
        link_neighbors[a].extend((b, c, d))
        link_neighbors[b].extend((a, c, d))
        link_neighbors[c].extend((a, b, d))
        link_neighbors[d].extend((a, b, c))

        pair_count[a][b] += 1
        pair_count[a][c] += 1
        pair_count[a][d] += 1
        pair_count[b][c] += 1
        pair_count[b][d] += 1
        pair_count[c][d] += 1

    # Check exact point degrees AND that each point's link triples partition X \ G(x).
    all_pts = set(range(v))
    for pt in range(v):
        rem = v - team_size[pt]
        must(rem % 3 == 0 and degree[pt] == rem // 3,
             f"Point {pt} degree {degree[pt]} != ({v}-{team_size[pt]})/3")
        nbrs = link_neighbors[pt]
        must(len(nbrs) == rem and len(set(nbrs)) == rem,
             f"Point {pt} link triples do not partition its {rem} cross-team neighbors")
        must(set(nbrs) == all_pts - set(teams[team_of[pt]]),
             f"Point {pt} neighbor set does not equal X \\ team({pt})")

    # Direct exhaustive check of EVERY unordered pair among all C(v, 2) pairs.
    once_pairs = 0
    zero_pairs = 0
    for u in range(v):
        row = pair_count[u]
        tu = team_of[u]
        for w in range(u + 1, v):
            cnt = row[w]
            if tu == team_of[w]:
                must(cnt == 0, f"Within-team pair ({u},{w}) appeared {cnt} times")
                zero_pairs += 1
            else:
                must(cnt == 1, f"Cross-team pair ({u},{w}) appeared {cnt} times")
                once_pairs += 1

    must(once_pairs == exp_cross and zero_pairs == exp_within,
         f"Pair totals mismatch: once={once_pairs} (exp {exp_cross}), zero={zero_pairs} (exp {exp_within})")

    # Recover teams purely from missing pairs (disjoint cliques of non-adjacency graph).
    closed_missing: List[frozenset[int]] = []
    for x in range(v):
        missing = {x}
        for y in range(v):
            if y == x:
                continue
            lo, hi = (x, y) if x < y else (y, x)
            if pair_count[lo][hi] == 0:
                missing.add(y)
        closed_missing.append(frozenset(missing))

    for x in range(v):
        cls = closed_missing[x]
        for y in cls:
            must(closed_missing[y] == cls, f"Missing-pair graph is not a disjoint union of cliques at ({x},{y})")

    recovered_teams = set(closed_missing)
    must(recovered_teams == declared_team_sets, "Recovered missing-pair teams != declared teams")

    return {
        "v": v,
        "blocks": len(blocks),
        "total_pairs": once_pairs + zero_pairs,
        "cross_pairs": once_pairs,
        "within_pairs": zero_pairs,
    }


def check_schedule_definition(
    t: int,
    s: int,
    teams: Sequence[Sequence[int]],
    blocks: Sequence[Sequence[int]],
) -> Dict[str, int]:
    return check_4gdd_general({2: t, 5: s}, teams, blocks)


def parse_generator_cycles(cycles: Sequence[Sequence[int]], n: int) -> Tuple[int, ...]:
    """Parse one permutation given as disjoint cycles on {0, ..., n-1}."""
    perm = list(range(n))
    seen: Set[int] = set()
    for cyc in cycles:
        must(isinstance(cyc, (list, tuple)) and len(cyc) >= 2, f"Invalid cycle {cyc!r}")
        for idx in cyc:
            must(is_strict_int(idx) and 0 <= idx < n, f"Cycle index {idx!r} out of range 0..{n-1}")
            must(idx not in seen, f"Generator cycles are not disjoint (repeated {idx})")
            seen.add(idx)
        L = len(cyc)
        for i in range(L):
            perm[cyc[i]] = cyc[(i + 1) % L]
    must(len(set(perm)) == n, "Generator is not a bijection")
    return tuple(perm)


def compose_perm(p: Tuple[int, ...], q: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def invert_perm(p: Tuple[int, ...]) -> Tuple[int, ...]:
    inv = [0] * len(p)
    for i, val in enumerate(p):
        inv[val] = i
    return tuple(inv)


def generate_perm_group(gens: Sequence[Tuple[int, ...]], n: int, expected_order: int) -> List[Tuple[int, ...]]:
    """Generate the full subgroup <gens> <= S_n and verify group axioms and exact order."""
    ident = tuple(range(n))
    group: Set[Tuple[int, ...]] = {ident}
    queue = deque([ident])
    while queue:
        cur = queue.popleft()
        for g in gens:
            for nxt in (compose_perm(g, cur), compose_perm(cur, g)):
                if nxt not in group:
                    group.add(nxt)
                    queue.append(nxt)
                    must(len(group) <= expected_order, f"Group order exceeded declared {expected_order}")

    must(len(group) == expected_order, f"Generated group order {len(group)} != declared order {expected_order}")
    for g in group:
        must(invert_perm(g) in group, "Generated set not closed under inversion")
    if len(group) <= 200:
        for g in group:
            for h in group:
                must(compose_perm(g, h) in group, "Generated set not closed under composition")
    return sorted(group)


def replay_recipe(t: int, s: int, recipe: dict, schedule: dict) -> Dict[str, object]:
    """
    Independently replay blocks from recipes.json and verify:
      - teams match schedule['teams']
      - exact permutation group order and axioms per part
      - strict orbit disjointness across all bases and parts
      - pair-orbit invariance and exact q*L = |P| orbit cover per part
      - exact set equality with schedule['blocks']
      - boundary structure (H, h, m) and outer/inner pair-partition check
    """
    v = 2 * t + 5 * s
    r_teams = recipe["teams"]
    s_teams = schedule["teams"]
    must({frozenset(tm) for tm in r_teams} == {frozenset(tm) for tm in s_teams},
         f"Recipe teams differ from schedule teams for ({t},{s})")

    team_of = [-1] * v
    for tid, tm in enumerate(r_teams):
        for x in tm:
            team_of[x] = tid

    parts = recipe["parts"]
    must(isinstance(parts, list) and len(parts) in (1, 2), f"Expected 1 or 2 parts for ({t},{s})")
    must("labels" not in parts[0], f"Outer part of ({t},{s}) unexpectedly specifies labels")

    expected_H: Set[int] = set()
    if len(parts) == 2:
        inner_labels = parts[1].get("labels")
        must(isinstance(inner_labels, list) and len(inner_labels) > 0, f"Missing inner labels for ({t},{s})")
        h = len(inner_labels)
        expected_H = set(range(v - h, v))
        must(set(inner_labels) == expected_H and len(set(inner_labels)) == h,
             f"Inner labels of ({t},{s}) do not match last {h} points")
    else:
        h = 0

    all_blocks: Set[Tuple[int, int, int, int]] = set()
    part_summaries: List[Tuple[int, int, int]] = []
    part_blocks_list: List[Set[Tuple[int, int, int, int]]] = []

    for pidx, part in enumerate(parts):
        labels = part.get("labels")
        if labels is None:
            labels = list(range(v))
        else:
            must(isinstance(labels, list) and len(set(labels)) == len(labels),
                 f"Invalid labels in part {pidx} of ({t},{s})")
            must(all(is_strict_int(x) and 0 <= x < v for x in labels),
                 f"Out-of-range label in part {pidx} of ({t},{s})")

        n = len(labels)
        decl_order = part["order"]
        must(is_strict_int(decl_order) and decl_order > 0, f"Invalid order {decl_order!r}")
        gens = [parse_generator_cycles(cyc_list, n) for cyc_list in part["generators"]]
        group = generate_perm_group(gens, n, decl_order)

        # Compute required local pairs for this part and verify group invariance & pair-orbit exact cover.
        req_local_pairs: Set[Tuple[int, int]] = set()
        for i in range(n):
            li = labels[i]
            for j in range(i + 1, n):
                lj = labels[j]
                if team_of[li] != team_of[lj]:
                    if pidx == 0 and (li in expected_H and lj in expected_H):
                        continue
                    req_local_pairs.add((i, j))

        pair_orbit_id: Dict[Tuple[int, int], int] = {}
        pair_orbit_size: List[int] = []
        for e in sorted(req_local_pairs):
            if e in pair_orbit_id:
                continue
            orb = {tuple(sorted((g[e[0]], g[e[1]]))) for g in group}
            must(orb <= req_local_pairs,
                 f"Group of part {pidx} in ({t},{s}) does not preserve required pair set")
            oid = len(pair_orbit_size)
            for img in orb:
                pair_orbit_id[img] = oid
            pair_orbit_size.append(len(orb))

        covered_pair_orbits: Set[int] = set()
        bases = part["bases"]
        must(isinstance(bases, list) and len(bases) > 0, f"Invalid bases in part {pidx} of ({t},{s})")

        part_blocks: Set[Tuple[int, int, int, int]] = set()
        for bidx, base in enumerate(bases):
            must(isinstance(base, list) and len(base) == 4 and len(set(base)) == 4,
                 f"Invalid base {bidx} in part {pidx} of ({t},{s})")
            must(all(is_strict_int(x) and 0 <= x < n for x in base),
                 f"Out-of-range base index in part {pidx} of ({t},{s})")

            orbit_local = {tuple(sorted(g[i] for i in base)) for g in group}
            L = len(orbit_local)

            # Check pair-orbit exact cover equation q * L == |P| with unique contributing base per orbit.
            sbase = sorted(base)
            b_pairs = [
                (sbase[0], sbase[1]), (sbase[0], sbase[2]), (sbase[0], sbase[3]),
                (sbase[1], sbase[2]), (sbase[1], sbase[3]), (sbase[2], sbase[3]),
            ]
            must(all(ep in pair_orbit_id for ep in b_pairs),
                 f"Base {bidx} in part {pidx} of ({t},{s}) uses forbidden pair")
            for oid, q in Counter(pair_orbit_id[ep] for ep in b_pairs).items():
                must(oid not in covered_pair_orbits,
                     f"Pair orbit {oid} covered by multiple bases in part {pidx} of ({t},{s})")
                must(q * L == pair_orbit_size[oid],
                     f"Orbit multiplicity mismatch q*L={q*L} != |P|={pair_orbit_size[oid]} in ({t},{s})")
                covered_pair_orbits.add(oid)

            orbit_labeled = {tuple(sorted(labels[i] for i in blk)) for blk in orbit_local}
            must(len(orbit_labeled) == L, f"Label map collapsed blocks in part {pidx} of ({t},{s})")
            must(not (orbit_labeled & part_blocks),
                 f"Base {bidx} in part {pidx} of ({t},{s}) duplicates block from earlier base")
            must(not (orbit_labeled & all_blocks),
                 f"Part {pidx} base {bidx} of ({t},{s}) duplicates block from earlier part")

            part_blocks.update(orbit_labeled)
            all_blocks.update(orbit_labeled)

        must(len(covered_pair_orbits) == len(pair_orbit_size),
             f"Part {pidx} of ({t},{s}) left uncovered pair orbits")

        part_summaries.append((decl_order, len(bases), len(part_blocks)))
        part_blocks_list.append(part_blocks)

    sched_blocks = {tuple(sorted(blk)) for blk in schedule["blocks"]}
    must(len(sched_blocks) == len(schedule["blocks"]), f"Schedule ({t},{s}) has duplicate blocks")
    must(all_blocks == sched_blocks, f"Replayed blocks != schedule blocks for ({t},{s})")

    # Check boundary crossing counts (m teams split 3 outside / 2 inside) and exact outer/inner pair split.
    m = 0
    if len(parts) == 2:
        for tm in r_teams:
            in_H = sum(1 for x in tm if x in expected_H)
            out_H = len(tm) - in_H
            if in_H > 0 and out_H > 0:
                must(len(tm) == 5 and out_H == 3 and in_H == 2,
                     f"Crossing team {tm} in ({t},{s}) splits {out_H}/{in_H}, expected 3/2")
                m += 1

        outer_pairs: Set[Tuple[int, int]] = set()
        for a, b, c, d in part_blocks_list[0]:
            for u, w in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
                must(not (u in expected_H and w in expected_H),
                     f"Outer block covers inner pair ({u},{w}) in ({t},{s})")
                must((u, w) not in outer_pairs, f"Outer double-cover ({u},{w}) in ({t},{s})")
                outer_pairs.add((u, w))

        inner_pairs: Set[Tuple[int, int]] = set()
        for blk in part_blocks_list[1]:
            must(all(x in expected_H for x in blk), f"Inner block leaves H in ({t},{s})")
            a, b, c, d = blk
            for u, w in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
                must((u, w) not in inner_pairs, f"Inner double-cover ({u},{w}) in ({t},{s})")
                inner_pairs.add((u, w))

        req_outer = {
            (u, w)
            for u in range(v)
            for w in range(u + 1, v)
            if team_of[u] != team_of[w] and not (u in expected_H and w in expected_H)
        }
        req_inner = {
            (u, w)
            for u in range(v)
            for w in range(u + 1, v)
            if team_of[u] != team_of[w] and (u in expected_H and w in expected_H)
        }
        must(outer_pairs == req_outer, f"Outer pair coverage mismatch in ({t},{s})")
        must(inner_pairs == req_inner, f"Inner pair coverage mismatch in ({t},{s})")

    return {
        "v": v,
        "t": t,
        "s": s,
        "h": h,
        "m": m,
        "outer": part_summaries[0],
        "inner": part_summaries[1] if len(parts) == 2 else None,
        "blocks": len(all_blocks),
        "pairs": v * (v - 1) // 2,
        "outer_block_set": part_blocks_list[0],
        "outer_team_set": {frozenset(tm) for tm in r_teams if not (set(tm) & expected_H)},
    }


def run_relabeling_and_corruption_tests(
    t: int,
    s: int,
    teams: List[List[int]],
    blocks: List[List[int]],
    recipe: dict,
    schedule: dict,
    rng: random.Random,
) -> Tuple[int, int]:
    """
    Run 5 random relabelings (must PASS) and 11 adversarial corruptions (must FAIL)
    for case (t, s).
    """
    v = 2 * t + 5 * s

    # Positive controls: 5 random relabelings of {0..v-1}.
    relabel_passed = 0
    for _ in range(5):
        perm = list(range(v))
        rng.shuffle(perm)
        r_teams = [[perm[x] for x in tm] for tm in teams]
        r_blocks = [[perm[x] for x in b] for b in blocks]
        rng.shuffle(r_teams)
        rng.shuffle(r_blocks)
        check_schedule_definition(t, s, r_teams, r_blocks)
        relabel_passed += 1

    team_of = [-1] * v
    for tid, tm in enumerate(teams):
        for x in tm:
            team_of[x] = tid
    canon_set = {tuple(sorted(b)) for b in blocks}

    corrupt_rejected = 0

    def expect_fail(desc: str, fn) -> None:
        nonlocal corrupt_rejected
        try:
            fn()
        except VerificationError:
            corrupt_rejected += 1
            return
        raise VerificationError(f"CHECKER ACCEPTED CORRUPTION [{t}_{s}]: {desc}")

    # 1. Degree-preserving AND team-profile-preserving teammate swap (2 blocks).
    swap_found = False
    for i in range(len(blocks)):
        b1 = blocks[i]
        t1 = {team_of[p]: p for p in b1}
        for j in range(i + 1, len(blocks)):
            b2 = blocks[j]
            t2 = {team_of[p]: p for p in b2}
            for st in set(t1) & set(t2):
                x, y = t1[st], t2[st]
                if x == y:
                    continue
                nb1 = tuple(sorted(y if p == x else p for p in b1))
                nb2 = tuple(sorted(x if p == y else p for p in b2))
                if nb1 != nb2 and nb1 not in canon_set and nb2 not in canon_set:
                    bad = [list(b) for b in blocks]
                    bad[i], bad[j] = list(nb1), list(nb2)
                    must(Counter(p for b in bad for p in b) == Counter(p for b in blocks for p in b),
                         "Internal test error: teammate swap altered degrees")
                    expect_fail("teammate swap", lambda bb=bad: check_schedule_definition(t, s, teams, bb))
                    swap_found = True
                    break
            if swap_found:
                break
        if swap_found:
            break
    must(swap_found, f"Could not construct teammate swap for ({t},{s})")

    # 2. Degree-preserving cross-team swap (2 blocks).
    cross_found = False
    for i in range(len(blocks)):
        b1 = blocks[i]
        t1_set = {team_of[p] for p in b1}
        for j in range(i + 1, len(blocks)):
            b2 = blocks[j]
            t2_set = {team_of[p] for p in b2}
            for x in b1:
                for y in b2:
                    if team_of[x] != team_of[y] and team_of[y] not in t1_set and team_of[x] not in t2_set:
                        nb1 = tuple(sorted(y if p == x else p for p in b1))
                        nb2 = tuple(sorted(x if p == y else p for p in b2))
                        if nb1 != nb2 and nb1 not in canon_set and nb2 not in canon_set:
                            bad = [list(b) for b in blocks]
                            bad[i], bad[j] = list(nb1), list(nb2)
                            expect_fail("cross-team swap", lambda bb=bad: check_schedule_definition(t, s, teams, bb))
                            cross_found = True
                            break
                if cross_found:
                    break
            if cross_found:
                break
        if cross_found:
            break
    must(cross_found, f"Could not construct cross-team swap for ({t},{s})")

    # 3. Degree-preserving 3-block cyclic point rotation (x1->b2, x2->b3, x3->b1).
    rot3_found = False
    for i in range(min(30, len(blocks))):
        b1 = blocks[i]
        t1_set = {team_of[p] for p in b1}
        for j in range(i + 1, min(60, len(blocks))):
            b2 = blocks[j]
            t2_set = {team_of[p] for p in b2}
            for k in range(j + 1, min(90, len(blocks))):
                b3 = blocks[k]
                t3_set = {team_of[p] for p in b3}
                for x1 in b1:
                    for x2 in b2:
                        if team_of[x1] == team_of[x2]:
                            continue
                        for x3 in b3:
                            if team_of[x3] in (team_of[x1], team_of[x2]):
                                continue
                            if (
                                team_of[x3] not in (t1_set - {team_of[x1]})
                                and team_of[x1] not in (t2_set - {team_of[x2]})
                                and team_of[x2] not in (t3_set - {team_of[x3]})
                            ):
                                nb1 = tuple(sorted(x3 if p == x1 else p for p in b1))
                                nb2 = tuple(sorted(x1 if p == x2 else p for p in b2))
                                nb3 = tuple(sorted(x2 if p == x3 else p for p in b3))
                                if len({nb1, nb2, nb3}) == 3 and not ({nb1, nb2, nb3} & canon_set):
                                    bad = [list(b) for b in blocks]
                                    bad[i], bad[j], bad[k] = list(nb1), list(nb2), list(nb3)
                                    must(Counter(p for b in bad for p in b) == Counter(p for b in blocks for p in b),
                                         "Internal test error: 3-block rotation altered degrees")
                                    expect_fail("3-block rotation", lambda bb=bad: check_schedule_definition(t, s, teams, bb))
                                    rot3_found = True
                                    break
                        if rot3_found:
                            break
                    if rot3_found:
                        break
                if rot3_found:
                    break
            if rot3_found:
                break
        if rot3_found:
            break
    must(rot3_found, f"Could not construct 3-block rotation for ({t},{s})")

    # 4. Duplicate block.
    bad_dup = [list(b) for b in blocks]
    bad_dup[1] = list(bad_dup[0][::-1])
    expect_fail("duplicate block", lambda: check_schedule_definition(t, s, teams, bad_dup))

    # 5. Dropped block.
    expect_fail("dropped block", lambda: check_schedule_definition(t, s, teams, blocks[:-1]))

    # 6. Extra valid-looking block (pick 4 points from 4 distinct teams not already a block).
    extra_blk = None
    for i0 in range(len(teams)):
        for i1 in range(i0 + 1, len(teams)):
            for i2 in range(i1 + 1, len(teams)):
                for i3 in range(i2 + 1, len(teams)):
                    cand = tuple(sorted((teams[i0][0], teams[i1][0], teams[i2][0], teams[i3][0])))
                    if cand not in canon_set:
                        extra_blk = list(cand)
                        break
                if extra_blk:
                    break
            if extra_blk:
                break
        if extra_blk:
            break
    must(extra_blk is not None, f"Could not construct extra block for ({t},{s})")
    expect_fail("extra block", lambda: check_schedule_definition(t, s, teams, blocks + [extra_blk]))

    # 7. Within-team pair corruption.
    bad_within = [list(b) for b in blocks]
    p0 = bad_within[0][0]
    teammate = next(x for x in teams[team_of[p0]] if x != p0)
    bad_within[0][1] = teammate
    expect_fail("within-team pair", lambda: check_schedule_definition(t, s, teams, bad_within))

    # 8. Team partition swap (preserving team sizes and full vertex coverage).
    bad_teams = [list(tm) for tm in teams]
    idx2 = next(i for i, tm in enumerate(bad_teams) if len(tm) == 2)
    idx5 = next(i for i, tm in enumerate(bad_teams) if len(tm) == 5)
    bad_teams[idx2][0], bad_teams[idx5][0] = bad_teams[idx5][0], bad_teams[idx2][0]
    expect_fail("team membership swap", lambda: check_schedule_definition(t, s, bad_teams, blocks))

    # 9-11. Recipe corruptions.
    bad_rec1 = copy.deepcopy(recipe)
    bad_rec1["parts"][0]["order"] += 1
    expect_fail("recipe wrong order", lambda: replay_recipe(t, s, bad_rec1, schedule))

    bad_rec2 = copy.deepcopy(recipe)
    bad_rec2["parts"][0]["bases"].pop()
    expect_fail("recipe dropped base", lambda: replay_recipe(t, s, bad_rec2, schedule))

    bad_rec3 = copy.deepcopy(recipe)
    bad_rec3["parts"][0]["bases"].append(list(bad_rec3["parts"][0]["bases"][0]))
    expect_fail("recipe duplicated base", lambda: replay_recipe(t, s, bad_rec3, schedule))

    return relabel_passed, corrupt_rejected


def verify_theorem_md_and_arithmetic(
    md_path: pathlib.Path,
    replays: Dict[str, Dict[str, object]],
    recipes: dict,
) -> None:
    """Verify every cell of THEOREM.md's table, worked example, shared outer, and divisibility proof."""
    # 1. Exhaustive arithmetic check of the necessary conditions for 0 <= t, s <= 200, t+s >= 7.
    for t in range(201):
        for s in range(201):
            if t + s < 7:
                continue
            v = 2 * t + 5 * s
            deg_ok = (t == 0 or (v - 2) % 3 == 0) and (s == 0 or (v - 5) % 3 == 0)
            cross = 4 * (t * (t - 1) // 2) + 10 * t * s + 25 * (s * (s - 1) // 2)
            blk_ok = (cross % 6 == 0)
            cond_thm = ((t + s) % 3 == 1) and (s % 4 in (0, 1))
            must((deg_ok and blk_ok) == cond_thm,
                 f"Necessary-condition equivalence failed at ({t},{s})")

    # 2. Parse and check all 17 rows of THEOREM.md's table.
    text = md_path.read_text(encoding="utf-8")
    row_re = re.compile(
        r"^\|\s*(\d+)\s*\|\s*\((\d+),(\d+)\)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*"
        r"(\d+)/(\d+)/(\d+)\s*\|\s*(-|\d+/\d+/\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|$",
        re.M,
    )
    rows = row_re.findall(text)
    must(len(rows) == 17, f"Expected 17 rows in THEOREM.md table, found {len(rows)}")

    for idx, r in enumerate(rows):
        v, t, s, h, m = map(int, r[:5])
        outer_triple = (int(r[5]), int(r[6]), int(r[7]))
        inner_str = r[8]
        inner_triple = None if inner_str == "-" else tuple(map(int, inner_str.split("/")))
        blks, pairs = int(r[9]), int(r[10])

        exp_t, exp_s, exp_b = THEOREM_5_1_CASES[idx]
        must((t, s) == (exp_t, exp_s), f"THEOREM.md row {idx} has ({t},{s}), expected ({exp_t},{exp_s})")
        rep = replays[f"{t}_{s}"]
        must(
            (v, h, m, outer_triple, inner_triple, blks, pairs)
            == (rep["v"], rep["h"], rep["m"], rep["outer"], rep["inner"], rep["blocks"], rep["pairs"]),
            f"THEOREM.md row ({t},{s}) mismatch",
        )
        must(blks == exp_b, f"THEOREM.md row ({t},{s}) blocks {blks} != {exp_b}")

    # 3. Verify the worked (4,12) example in THEOREM.md.
    p1_4_12 = recipes["4_12"]["parts"][1]
    L14 = p1_4_12["labels"]
    must(set(L14) == set(range(54, 68)) and len(L14) == 14, "(4,12) inner H != {54..67}")
    must(p1_4_12["bases"] == [[0, 1, 4, 6]], "(4,12) inner base != [0,1,4,6]")
    dists = {min((b - a) % 14, (a - b) % 14) for i, a in enumerate([0, 1, 4, 6]) for b in [0, 1, 4, 6][i + 1 :]}
    must(dists == {1, 2, 3, 4, 5, 6}, "(4,12) base circular distances != {1..6}")
    mapped_first3 = [{L14[i], L14[i + 7]} for i in range(3)]
    must(mapped_first3 == [{54, 57}, {55, 58}, {56, 59}], "(4,12) first three inner pairs mismatch")

    # 4. Verify shared 695-block outer (and outer teams) between (25,9) and (15,13).
    must(replays["25_9"]["outer_block_set"] == replays["15_13"]["outer_block_set"],
         "(25,9) and (15,13) outer blocks differ")
    must(len(replays["25_9"]["outer_block_set"]) == 695, "Shared outer block count != 695")
    must(replays["25_9"]["outer_team_set"] == replays["15_13"]["outer_team_set"],
         "(25,9) and (15,13) outer teams differ")


def solve_resolvable_3gdd(
    group_sizes: Sequence[int],
    stop_at_first: bool = False,
) -> Dict[str, object]:
    """
    Exact cover solver for resolvable 3-GDDs of arbitrary group type `group_sizes`.
    A resolvable 3-GDD of type g_1 ... g_u on n = sum(g_i) points with r parallel classes
    (where n % 3 == 0, every pair across distinct groups lies in 1 triangle, and every
    parallel class partitions the n points into n/3 transversal triangles) is equivalent
    to a 4-GDD obtained by adding one new group of size r (one point per parallel class).

    Uses MRV exact cover over ALL valid parallel classes with zero symmetry assumptions.
    """
    t0 = time.perf_counter()
    n = sum(group_sizes)
    must(n % 3 == 0, f"n={n} not divisible by 3")
    pts_per_class = n // 3

    team_of: List[int] = []
    for tid, sz in enumerate(group_sizes):
        team_of.extend([tid] * sz)

    edges: List[Tuple[int, int]] = []
    edge_bit: Dict[Tuple[int, int], int] = {}
    for u in range(n):
        for w in range(u + 1, n):
            if team_of[u] != team_of[w]:
                edge_bit[(u, w)] = len(edges)
                edges.append((u, w))
    num_edges = len(edges)
    edges_per_class = n  # pts_per_class * 3 == n
    must(num_edges % edges_per_class == 0, f"num_edges={num_edges} not divisible by {edges_per_class}")
    num_classes = num_edges // edges_per_class
    ALL_EDGES = (1 << num_edges) - 1
    ALL_PTS = (1 << n) - 1

    # All valid transversal triangles (3 points in 3 distinct groups).
    tris_by_min: List[List[Tuple[int, int, Tuple[int, int, int]]]] = [[] for _ in range(n)]
    tri_count = 0
    for a in range(n):
        for b in range(a + 1, n):
            if team_of[a] == team_of[b]:
                continue
            for c in range(b + 1, n):
                if team_of[c] == team_of[a] or team_of[c] == team_of[b]:
                    continue
                pmask = (1 << a) | (1 << b) | (1 << c)
                emask = (1 << edge_bit[(a, b)]) | (1 << edge_bit[(a, c)]) | (1 << edge_bit[(b, c)])
                tris_by_min[a].append((pmask, emask, (a, b, c)))
                tri_count += 1

    # Enumerate every parallel class (exact partition of {0..n-1} into n/3 transversal triangles).
    pclass_masks: List[int] = []
    pclass_tris: List[Tuple[Tuple[int, int, int], ...]] = []
    cur_tris: List[Tuple[int, int, int]] = []

    def gen_pclasses(used_pts: int, used_edges: int) -> None:
        if used_pts == ALL_PTS:
            pclass_masks.append(used_edges)
            pclass_tris.append(tuple(cur_tris))
            return
        rem = ALL_PTS ^ used_pts
        p = (rem & -rem).bit_length() - 1
        for pmask, emask, tri in tris_by_min[p]:
            if (used_pts & pmask) == 0:
                cur_tris.append(tri)
                gen_pclasses(used_pts | pmask, used_edges | emask)
                cur_tris.pop()

    gen_pclasses(0, 0)
    must(len(pclass_masks) == len(set(pclass_masks)), "Duplicate parallel class edge mask")
    num_pclasses = len(pclass_masks)

    edge_to_pclasses: List[List[int]] = [[] for _ in range(num_edges)]
    for cid, emask in enumerate(pclass_masks):
        m = emask
        while m:
            lsb = m & -m
            edge_to_pclasses[lsb.bit_length() - 1].append(cid)
            m ^= lsb

    nodes_by_depth = [0] * (num_classes + 1)
    first_witness: Optional[List[int]] = None
    solutions = 0
    chosen: List[int] = []

    def search(depth: int, covered: int, candidates: List[int]) -> bool:
        nonlocal solutions, first_witness
        nodes_by_depth[depth] += 1
        if depth == num_classes:
            if covered == ALL_EDGES:
                solutions += 1
                if first_witness is None:
                    first_witness = list(chosen)
                return stop_at_first
            return False

        uncovered = ALL_EDGES ^ covered
        if depth == 0:
            # Pick edge with fewest covering parallel classes.
            best_e = min(range(num_edges), key=lambda e: len(edge_to_pclasses[e]))
            best_cands = edge_to_pclasses[best_e]
        else:
            counts = [0] * num_edges
            for cid in candidates:
                m = pclass_masks[cid]
                while m:
                    lsb = m & -m
                    counts[lsb.bit_length() - 1] += 1
                    m ^= lsb
            best_e = -1
            best_len = 10**9
            m = uncovered
            while m:
                lsb = m & -m
                e = lsb.bit_length() - 1
                c = counts[e]
                if c < best_len:
                    best_len = c
                    best_e = e
                    if c == 0:
                        return False
                m ^= lsb
            bit_e = 1 << best_e
            best_cands = [cid for cid in candidates if pclass_masks[cid] & bit_e]

        for cid in best_cands:
            cmask = pclass_masks[cid]
            new_cov = covered | cmask
            chosen.append(cid)
            if depth + 1 == num_classes:
                if new_cov == ALL_EDGES:
                    nodes_by_depth[num_classes] += 1
                    solutions += 1
                    if first_witness is None:
                        first_witness = list(chosen)
                    if stop_at_first:
                        chosen.pop()
                        return True
            else:
                if depth == 0:
                    next_cands = [x for x in range(num_pclasses) if (pclass_masks[x] & new_cov) == 0]
                else:
                    next_cands = [x for x in candidates if (pclass_masks[x] & cmask) == 0]
                if next_cands:
                    if search(depth + 1, new_cov, next_cands):
                        chosen.pop()
                        return True
            chosen.pop()
        return False

    search(0, 0, [])
    elapsed = time.perf_counter() - t0

    # If a witness was found, build the lifted 4-GDD and verify it directly from the definition!
    lifted_verified = False
    if first_witness is not None:
        lifted_teams: List[List[int]] = []
        offset = 0
        for sz in group_sizes:
            lifted_teams.append(list(range(offset, offset + sz)))
            offset += sz
        new_group = list(range(n, n + num_classes))
        lifted_teams.append(new_group)
        lifted_blocks: List[List[int]] = []
        for r_idx, cid in enumerate(first_witness):
            pt_new = n + r_idx
            for a, b, c in pclass_tris[cid]:
                lifted_blocks.append([a, b, c, pt_new])
        size_counts = Counter(list(group_sizes) + [num_classes])
        check_4gdd_general(dict(size_counts), lifted_teams, lifted_blocks)
        lifted_verified = True

    return {
        "group_sizes": list(group_sizes),
        "new_group_size": num_classes,
        "triangles": tri_count,
        "parallel_classes": num_pclasses,
        "nodes_by_depth": nodes_by_depth,
        "solutions": solutions,
        "lifted_4gdd_verified": lifted_verified,
        "elapsed_sec": round(elapsed, 3),
    }


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent
    schedules = load_json_no_dup_keys(root / "schedules.json")
    recipes = load_json_no_dup_keys(root / "recipes.json")

    expected_keys = [f"{t}_{s}" for t, s, _ in THEOREM_5_1_CASES]
    must(list(schedules.keys()) == expected_keys, f"schedules.json keys mismatch: {list(schedules.keys())}")
    must(list(recipes.keys()) == expected_keys, f"recipes.json keys mismatch: {list(recipes.keys())}")

    rng = random.Random(20261221)
    total_blocks = 0
    total_pairs = 0
    total_cross = 0
    total_within = 0
    total_relabels = 0
    total_corruptions = 0
    replays: Dict[str, Dict[str, object]] = {}

    print("Independent verification of all 17 cases from Abel et al. (2022) Theorem 5.1:")
    print(f"{'Case':>8} {'v':>4} {'Blocks':>7} {'Pairs':>7} {'Cross':>7} {'Within':>7} {'Outer':>12} {'Inner':>12} {'Relab':>6} {'Corrupt':>8}")
    print("-" * 92)

    for t, s, exp_b in THEOREM_5_1_CASES:
        key = f"{t}_{s}"
        must(t >= 0 and s >= 0 and t + s >= 7 and (t + s) % 3 == 1 and s % 4 in (0, 1) and (t, s) != (6, 1),
             f"Case ({t},{s}) fails Theorem 5.1 hypotheses")

        sched = schedules[key]
        rec = recipes[key]

        stats = check_schedule_definition(t, s, sched["teams"], sched["blocks"])
        must(stats["blocks"] == exp_b, f"Block count mismatch for ({t},{s})")

        rep = replay_recipe(t, s, rec, sched)
        replays[key] = rep

        r_ok, c_ok = run_relabeling_and_corruption_tests(
            t, s, sched["teams"], sched["blocks"], rec, sched, rng
        )

        total_blocks += stats["blocks"]
        total_pairs += stats["total_pairs"]
        total_cross += stats["cross_pairs"]
        total_within += stats["within_pairs"]
        total_relabels += r_ok
        total_corruptions += c_ok

        outer_s = "/".join(map(str, rep["outer"]))
        inner_s = "-" if rep["inner"] is None else "/".join(map(str, rep["inner"]))
        print(
            f"{key:>8} {stats['v']:>4} {stats['blocks']:>7} {stats['total_pairs']:>7} "
            f"{stats['cross_pairs']:>7} {stats['within_pairs']:>7} {outer_s:>12} {inner_s:>12} "
            f"{r_ok:>4}/5 {c_ok:>6}/11"
        )

    print("-" * 92)
    print(
        f"{'TOTAL':>8} {'':>4} {total_blocks:>7} {total_pairs:>7} "
        f"{total_cross:>7} {total_within:>7} {'':>12} {'':>12} "
        f"{total_relabels:>4}/85 {total_corruptions:>6}/187"
    )

    must(total_blocks == 10702, f"Expected 10702 blocks, got {total_blocks}")
    must(total_pairs == 66491, f"Expected 66491 pairs, got {total_pairs}")
    must(total_cross == 64212, f"Expected 64212 cross pairs, got {total_cross}")
    must(total_within == 2279, f"Expected 2279 within pairs, got {total_within}")
    must(total_relabels == 85 and total_corruptions == 187, "Control count mismatch")

    verify_theorem_md_and_arithmetic(root / "THEOREM.md", replays, recipes)
    print("\nTHEOREM.md table (17 rows), arithmetic equivalence, (4,12) example, shared (25,9)/(15,13) outer: PASS")

    # Calibrated independent proof of the (6,1) exclusion:
    pos1 = solve_resolvable_3gdd([1] * 9, stop_at_first=True)
    must(pos1["solutions"] >= 1 and pos1["lifted_4gdd_verified"], "Positive control 1^9 4^1 failed")
    pos2 = solve_resolvable_3gdd([3] * 3, stop_at_first=True)
    must(pos2["solutions"] >= 1 and pos2["lifted_4gdd_verified"], "Positive control 3^4 failed")
    neg1 = solve_resolvable_3gdd([2] * 3, stop_at_first=False)
    must(neg1["solutions"] == 0, "Negative control 2^4 unexpectedly found a solution")
    excl = solve_resolvable_3gdd([2] * 6, stop_at_first=False)
    must(excl["solutions"] == 0, "Exclusion 2^6 5^1 unexpectedly found a solution")

    print(
        f"Exclusion solver calibration: 1^9 4^1 FOUND+VERIFIED ({pos1['elapsed_sec']}s), "
        f"3^4 FOUND+VERIFIED ({pos2['elapsed_sec']}s), "
        f"2^4 EXCLUDED ({neg1['solutions']} sols, {neg1['elapsed_sec']}s)"
    )
    print(
        f"Exclusion (6,1) [type 2^6 5^1]: PASS "
        f"(triangles={excl['triangles']}, parallel_classes={excl['parallel_classes']}, "
        f"nodes={excl['nodes_by_depth']}, solutions={excl['solutions']}, elapsed={excl['elapsed_sec']}s)"
    )
    print("\nALL INDEPENDENT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
