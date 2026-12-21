# Completing the existence theorem for 4-GDDs of type $2^t 5^s$

Can a set of people split into $t$ teams of two and $s$ teams of five always meet in groups of four so that every pair from different teams meets exactly once and teammates never meet? For nonnegative integers $t, s$ with $t + s \ge 7$, whenever the necessary conditions $t + s \equiv 1 \pmod 3$, $s \equiv 0$ or $1 \pmod 4$, and $(t, s) \ne (6, 1)$ hold, **yes — all seventeen remaining possible exceptions in Theorem 5.1 of Abel, Britz, Bunjamin and Combe (2022) now have explicit, independently verified schedules.**

## Main statement

**Theorem.** For nonnegative integers $t, s$ with $t + s \ge 7$, an index-one group divisible design of block size four (4-GDD) of type $2^t 5^s$ exists if and only if

$$
t + s \equiv 1 \pmod 3,\qquad s \equiv 0\ \text{or}\ 1 \pmod 4,\qquad (t, s) \ne (6, 1).
$$

R. Julian R. Abel, Thomas Britz, Yudhistira A. Bunjamin and Diana Combe, [*Group divisible designs with block size 4 and group sizes 2 and 5*](https://doi.org/10.1002/jcd.21830), *Journal of Combinatorial Designs* **30**(6) (2022), 367–383 ([arXiv:2109.11221v2, page 11](https://arxiv.org/pdf/2109.11221v2#page=11), checked 21 December 2026), proved this criterion outside seventeen possible exceptions on 68 through 113 points. Supplying explicit designs for all seventeen parameter pairs settles the remaining cases and completes the existence theorem under Theorem 5.1's hypotheses.

See [THEOREM.md](THEOREM.md) for the proof summary, deterministic permutation-orbit development rules, boundary-crossing structure, worked example for $(4, 12)$, shared outer design for $(25, 9)$ and $(15, 13)$, and verification summary for the definite exclusion $(6, 1)$.

## The seventeen schedules (68–113 points)

Complete labeled schedules (`teams` and `blocks` on $0, \dots, v-1$) are stored in [schedules.json](schedules.json) under keys `t_s`, and compact permutation-group recipes generating the exact same block sets are stored in [recipes.json](recipes.json). Together the seventeen designs contain **10,702** four-element blocks and **66,491** unordered pairs (64,212 across-team pairs occurring once and 2,279 within-team pairs occurring zero times).

| People ($v$) | Type ($2^t 5^s$) | Blocks | Cross-team pairs | Within-team pairs | Compact recipe ([recipes.json](recipes.json)) |
|---:|---|---:|---:|---:|---|
| 68 | $2^{4} 5^{12}$ | 359 | 2,154 | 124 | outer order 9 (41 bases) + inner $h=14$ order 14 (1 base) |
| 71 | $2^{23} 5^{5}$ | 402 | 2,412 | 73 | outer order 12 (38 bases) + inner $h=20$ order 5 (6 bases) |
| 71 | $2^{13} 5^{9}$ | 397 | 2,382 | 103 | outer order 12 (31 bases) + inner $h=23$ order 3 (13 bases) |
| 71 | $2^{3} 5^{13}$ | 392 | 2,352 | 133 | order 12, 36 bases |
| 83 | $2^{29} 5^{5}$ | 554 | 3,324 | 79 | outer order 12 (45 bases) + inner $h=23$ order 3 (13 bases) |
| 86 | $2^{23} 5^{8}$ | 592 | 3,552 | 103 | outer order 20 (28 bases) + inner $h=26$ order 3 (19 bases) |
| 89 | $2^{22} 5^{9}$ | 634 | 3,804 | 112 | outer order 15 (44 bases) + inner $h=14$ order 14 (1 base) |
| 89 | $2^{12} 5^{13}$ | 629 | 3,774 | 142 | outer order 9 (66 bases) + inner $h=26$ order 3 (19 bases) |
| 89 | $2^{2} 5^{17}$ | 624 | 3,744 | 172 | outer order 15 (42 bases) + inner $h=14$ order 14 (1 base) |
| 92 | $2^{26} 5^{8}$ | 680 | 4,080 | 106 | outer order 21 (32 bases) + inner $h=29$ order 6 (13 bases) |
| 92 | $2^{16} 5^{12}$ | 675 | 4,050 | 136 | order 15, 45 bases |
| 92 | $2^{6} 5^{16}$ | 670 | 4,020 | 166 | outer order 9 (74 bases) + inner $h=29$ order 6 (13 bases) |
| 95 | $2^{25} 5^{9}$ | 725 | 4,350 | 115 | outer order 15 (49 bases) + inner $h=20$ order 5 (6 bases) |
| 95 | $2^{15} 5^{13}$ | 720 | 4,320 | 145 | outer order 15 (49 bases) + inner $h=20$ order 5 (5 bases) |
| 95 | $2^{5} 5^{17}$ | 715 | 4,290 | 175 | outer order 15 (47 bases) + inner $h=20$ order 5 (6 bases) |
| 107 | $2^{11} 5^{17}$ | 915 | 5,490 | 181 | outer order 15 (57 bases) + inner $h=32$ order 16 (5 bases) |
| 113 | $2^{4} 5^{21}$ | 1,019 | 6,114 | 214 | outer order 15 (68 bases) + inner $h=23$ order 3 (13 bases) |
| **Total (17 cases)** | | **10,702** | **64,212** | **2,279** | **66,491 unordered pairs** |

## Verify everything

Requires Python 3.9 or later with the standard library only. From the repository root, run:

```sh
python independent_verify.py
python replay.py --test
python exclusion.py
```

All three scripts also pass unchanged under `python -O`.

- [independent_verify.py](independent_verify.py) is written from scratch directly from the mathematical definition of an index-one 4-GDD without importing the finder's code. It checks all 17 parameter pairs against Theorem 5.1, verifies strict team partitions, block counts, distinct teams per block, point degrees, link-triple partitions, and every unordered pair directly (66,491 pairs across 10,702 blocks), recovers all teams purely from missing-pair cliques, deterministically replays every recipe in [recipes.json](recipes.json) (verifying permutation-group axioms, exact orders, pair-orbit invariance, exact $qL = |P|$ orbit coverage, boundary crossing splits, and exact block-set equality with [schedules.json](schedules.json)), audits every row and remark in [THEOREM.md](THEOREM.md), checks 85 random relabelings (5 per design), rejects 187 adversarial corruptions (11 per design, including degree- and team-profile-preserving teammate swaps and 3-block degree-preserving rotations), and independently proves the $(6, 1)$ exclusion via MRV exact cover calibrated on positive controls ($1^9 4^1$, $3^4$) and a negative control ($2^4$).
- [replay.py](replay.py) provides the finder's companion regeneration, pair-orbit, direct pair-count, and 68-corruption check (`--test`).
- [exclusion.py](exclusion.py) provides the finder's companion exhaustive backtracking check for the excluded case $(6, 1)$ (4,960 parallel classes of triples on $K_{2,2,2,2,2,2}$, zero covers).

[SHA256SUMS.txt](SHA256SUMS.txt) lists the SHA-256 checksums of the other eight files in this repository. To preserve exact LF line endings and verify every file byte-for-byte with GNU Coreutils:

```sh
git clone -c core.autocrlf=false https://github.com/cbnnexus/gdd-block-size-four-2-5.git
cd gdd-block-size-four-2-5
sha256sum -c SHA256SUMS.txt
```

## Scope, limitations, and credit

- **Dependence on published theorem:** Outside the seventeen finite schedules and the $(6, 1)$ exclusion verified here, the general existence theorem relies on Abel, Britz, Bunjamin and Combe (2022), Theorem 5.1 (`10.1002/jcd.21830` / `arXiv:2109.11221v2`), and its cited references without re-proving those earlier constructions.
- **Exact scope:** The theorem applies to nonnegative integers $t, s$ with $t + s \ge 7$. It asserts existence of index-one 4-GDDs only: no resolvability or arrangement into simultaneous rounds, no uniqueness or classification, and no assertion for $t + s < 7$.
- **Verification and peer review:** All finite checks are computational (independently run in Python and Node.js). The work has not undergone formal proof-assistant (Lean) verification or external human peer review.
- **Prior art:** Searches across Crossref, Semantic Scholar, OpenCitations, OpenAlex, author ORCID records, arXiv, Zenodo, EuropePMC, and GitHub through 21 December 2026 found no earlier constructions for these seventeen types; however, paywalled full texts of recent papers and theses could only be checked via abstracts, metadata, and search snippets, and unindexed or unpublished work may exist. We make no priority claim.

**Christopher Nelson** · Multitude Observatory - Multipass AI LLC

[ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574) · support@multipassai.com

Multitude ran autonomous AI sessions for this work. GPT found the seventeen constructions, drafted [THEOREM.md](THEOREM.md), and wrote the companion scripts ([replay.py](replay.py), [exclusion.py](exclusion.py)). Gemini wrote [independent_verify.py](independent_verify.py) from the definition, audited the theorem statement, tables, and live source, refreshed the prior-art search, and independently verified all seventeen schedules and the $(6, 1)$ exclusion.

[MIT License](LICENSE)
