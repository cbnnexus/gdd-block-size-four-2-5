"""Regenerate and verify the 17 schedules. Python 3.9+, standard library."""
import argparse
import json
from collections import Counter
from copy import deepcopy
from itertools import combinations
from pathlib import Path

CASES = {
    (4, 12): 359, (23, 5): 402, (13, 9): 397, (3, 13): 392,
    (29, 5): 554, (23, 8): 592, (22, 9): 634, (12, 13): 629,
    (2, 17): 624, (26, 8): 680, (16, 12): 675, (6, 16): 670,
    (25, 9): 725, (15, 13): 720, (5, 17): 715, (11, 17): 915,
    (4, 21): 1019,
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_keys(items):
    obj = dict(items)
    require(len(obj) == len(items), 'repeated JSON key')
    return obj


def points(xs, v):
    require(all(type(x) is int and 0 <= x < v for x in xs), 'point label')
    require(len(set(xs)) == len(xs), 'repeated point')


def permutations(part, n):
    identity = list(range(n))
    generators = []
    for cycles in part['generators']:
        p = identity.copy()
        points([x for cycle in cycles for x in cycle], n)
        for cycle in cycles:
            require(len(cycle) >= 2, 'trivial cycle')
            for x, y in zip(cycle, cycle[1:] + cycle[:1]):
                p[x] = y
        require(sorted(p) == identity, 'invalid permutation')
        generators.append(p)
    group = [identity]
    # Iteration visits each newly appended permutation as well.
    for p in group:
        for g in generators:
            q = [g[x] for x in p]
            if q not in group:
                group.append(q)
                require(len(group) <= part['order'], 'too many permutations')
    require(len(group) == part['order'], 'wrong order')
    return group


def construct(recipe):
    teams = recipe['teams']
    v = sum(map(len, teams))
    points([x for g in teams for x in g], v)
    owner = {x: i for i, team in enumerate(teams) for x in team}
    parts = recipe['parts']
    require(len(parts) in (1, 2) and 'labels' not in parts[0], 'parts')
    hole = set(parts[1]['labels']) if len(parts) == 2 else set()
    blocks = []
    for index, part in enumerate(parts):
        labels = part.get('labels', list(range(v)))
        points(labels, v)
        group = permutations(part, len(labels))
        # Pair orbits in local coordinates. The first part omits hole pairs.
        needed = set()
        for i, j in combinations(range(len(labels)), 2):
            x, y = labels[i], labels[j]
            if owner[x] != owner[y] and (index == 1 or x not in hole or y not in hole):
                needed.add((i, j))

        def orbit(xs):
            return {tuple(sorted(p[x] for x in xs)) for p in group}

        column = {}
        sizes = []
        for pair in sorted(needed):
            if pair in column:
                continue
            images = orbit(pair)
            require(images <= needed, 'pair set not invariant')
            for image in images:
                column[image] = len(sizes)
            sizes.append(len(images))

        used = set()
        for base in part['bases']:
            points(base, len(labels))
            require(len(base) == 4, 'base size')
            images = orbit(base)
            pairs = list(combinations(sorted(base), 2))
            require(set(pairs) <= needed, 'forbidden base pair')
            for c, q in Counter(column[e] for e in pairs).items():
                require(c not in used and q * len(images) == sizes[c], 'pair orbit')
                used.add(c)
            blocks.extend(sorted(labels[i] for i in b) for b in images)
        require(len(used) == len(sizes), 'missing orbit')
    return dict(teams=teams, blocks=sorted(blocks))


def check(t, s, data):
    v = 2*t + 5*s
    teams, blocks = data['teams'], data['blocks']
    require(sorted(map(len, teams)) == [2]*t + [5]*s, 'team sizes')
    points([x for g in teams for x in g], v)
    group = {x: i for i, g in enumerate(teams) for x in g}
    require(len(blocks) == CASES[t, s], 'block count')
    counts, degree = Counter(), Counter()
    seen = set()
    for b in blocks:
        points(b, v)
        require(len(b) == 4 and len({group[x] for x in b}) == 4, 'four teams')
        key = tuple(sorted(b))
        require(key not in seen, 'duplicate block')
        seen.add(key)
        degree.update(key)
        counts.update(combinations(key, 2))
    for i in range(v):
        require(degree[i]*3 == v - len(teams[group[i]]), 'degree')
        for j in range(i):
            require(counts[j, i] == int(group[i] != group[j]), 'pair multiplicity')
    for i in range(v):
        missing = {j for j in range(v) if counts[min(i, j), max(i, j)] == 0}
        require(missing == set(teams[group[i]]), 'team recovery')


def corruptions(t, s, data):
    def reject(bad, expected):
        try:
            check(t, s, bad)
        except ValueError as error:
            require(str(error) == expected, 'unexpected rejection reason')
            return
        raise ValueError('accepted damaged schedule')

    bad = deepcopy(data)
    bad['teams'][0][0] = bad['teams'][1][0]
    reject(bad, 'repeated point')
    bad = deepcopy(data)
    bad['blocks'][1] = bad['blocks'][0][::-1]
    reject(bad, 'duplicate block')
    bad = deepcopy(data)
    bad['blocks'][0][1] = bad['blocks'][0][0]
    reject(bad, 'repeated point')
    # Exchanging teammates between two different blocks keeps all degrees
    # and even preserves the four team indices in each of those blocks.
    bad = deepcopy(data)
    a, b = data['teams'][0][:2]
    left = next(block for block in bad['blocks'] if a in block)
    right = next(block for block in bad['blocks'] if b in block)
    left[left.index(a)], right[right.index(b)] = b, a
    reject(bad, 'pair multiplicity')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true', help='also test corruptions')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent

    def load(name):
        return json.loads((root / name).read_text(encoding='utf-8'),
                          object_pairs_hook=unique_keys)

    recipes = load('recipes.json')
    schedules = load('schedules.json')
    names = {f'{t}_{s}' for t, s in CASES}
    require(recipes.keys() == schedules.keys() == names, 'case list')
    blocks = pairs = 0
    for t, s in CASES:
        name = f'{t}_{s}'
        data = schedules[name]
        check(t, s, data)
        require(construct(recipes[name]) == data, 'development mismatch')
        if args.test:
            corruptions(t, s, data)
        v = 2*t + 5*s
        blocks += len(data['blocks'])
        pairs += v*(v-1)//2
        print(f'PASS ({t},{s})  v={v}  blocks={len(data["blocks"])}')
    require((blocks, pairs) == (10702, 66491), 'totals')
    print(f'{len(CASES)} designs, {blocks} blocks, {pairs} unordered pairs')
    if args.test:
        print('Rejected all 68 damaged schedules, including 17 teammate swaps.')


if __name__ == '__main__':
    main()
