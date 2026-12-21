# Completing the existence theorem for 4-GDDs of type $2^t5^s$

**Theorem.** For nonnegative integers $t,s$ with $t+s\ge 7$, an index-one group divisible design of block size four and type $2^t5^s$ exists if and only if

$$
t+s\equiv 1\pmod 3,\qquad s\equiv 0\ \text{or}\ 1\pmod 4,\qquad (t,s)\ne(6,1).
$$

The groups are $t$ teams of two and $s$ teams of five on $v=2t+5s$ points. Each block is a set of four points. Pairs on distinct teams occur exactly once. Pairs on the same team never occur. There is no condition on rounds.

## Proof

A point on a team of size $g$ has $v-g$ neighbors. Each incident block accounts for three, so its degree is $(v-g)/3$. Both possible team sizes are congruent to two modulo three, giving $t+s\equiv 1\pmod 3$. The number of pairs between teams is

$$
4\binom{t}{2}+10ts+25\binom{s}{2}=6b,
$$

where $b$ is the number of blocks. Thus $\binom{s}{2}$ is even, giving the second congruence.

R. Julian R. Abel, Thomas Britz, Yudhistira A. Bunjamin and Diana Combe, [*Group divisible designs with block size 4 and group sizes 2 and 5*](https://doi.org/10.1002/jcd.21830), *Journal of Combinatorial Designs* **30** (2022), 367-383, Theorem 5.1, give the exclusion $(6,1)$ and the sufficiency result apart from seventeen possible exceptions. The [second arXiv version, page 11](https://arxiv.org/pdf/2109.11221v2#page=11) gives the same list. We use their result for the cases outside that list.

The following table covers exactly those seventeen pairs. For each row, the key `t_s` of [schedules.json](schedules.json) gives `teams` and `blocks` on the integers $0,\ldots,v-1$. The verification below checks all pairs directly in these finite certificates. Every row passes, so the cited result implies the theorem.

## Constructions

In the table $H$ consists of the last $h$ labels. Exactly $m$ teams meet both $H$ and its complement, each in two and three points respectively. Each triple of numbers in a part column gives the permutation group order, the number of base blocks and the number of distinct developed blocks, in that order. The last column counts all unordered pairs, including those within teams.

| $v$ | $(t,s)$ | $h$ | $m$ | Outer | Inner | Blocks | Pairs |
|---:|:---|---:|---:|:---|:---|---:|---:|
| 68 | (4,12) | 14 | 3 | 9/41/345 | 14/1/14 | 359 | 2278 |
| 71 | (23,5) | 20 | 5 | 12/38/372 | 5/6/30 | 402 | 2485 |
| 71 | (13,9) | 23 | 8 | 12/31/358 | 3/13/39 | 397 | 2485 |
| 71 | (3,13) | 0 | 0 | 12/36/392 | - | 392 | 2485 |
| 83 | (29,5) | 23 | 4 | 12/45/515 | 3/13/39 | 554 | 3403 |
| 86 | (23,8) | 26 | 0 | 20/28/545 | 3/19/47 | 592 | 3655 |
| 89 | (22,9) | 14 | 0 | 15/44/620 | 14/1/14 | 634 | 3916 |
| 89 | (12,13) | 26 | 0 | 9/66/582 | 3/19/47 | 629 | 3916 |
| 89 | (2,17) | 14 | 5 | 15/42/610 | 14/1/14 | 624 | 3916 |
| 92 | (26,8) | 29 | 7 | 21/32/616 | 6/13/64 | 680 | 4186 |
| 92 | (16,12) | 0 | 0 | 15/45/675 | - | 675 | 4186 |
| 92 | (6,16) | 29 | 6 | 9/74/606 | 6/13/64 | 670 | 4186 |
| 95 | (25,9) | 20 | 0 | 15/49/695 | 5/6/30 | 725 | 4465 |
| 95 | (15,13) | 20 | 0 | 15/49/695 | 5/5/25 | 720 | 4465 |
| 95 | (5,17) | 20 | 5 | 15/47/685 | 5/6/30 | 715 | 4465 |
| 107 | (11,17) | 32 | 5 | 15/57/835 | 16/5/80 | 915 | 5671 |
| 113 | (4,21) | 23 | 5 | 15/68/980 | 3/13/39 | 1019 | 6328 |

[recipes.json](recipes.json) specifies the partition and the base blocks for every row. Use the following deterministic development for each `part` in `parts`.

1. Work on the indices of `labels`, starting at zero. If the list is absent, use the identity list $0,\ldots,v-1$.
2. Each entry of `generators` is one permutation written as disjoint cycles. Send each cycle entry to the next, the last back to the first, and fix unlisted indices. Start with the identity and repeatedly compose with the generators until no further permutation appears. The number obtained is `order`.
3. For each four-set in `bases` take all its distinct unordered images under that group. Replace each image index $i$ by `labels[i]`. Concatenate the results over bases and parts. No two different bases may supply the same block.

The outer blocks cover precisely the required pairs with at least one endpoint outside $H$. The inner blocks cover precisely the required pairs contained in $H$. Each team crossing the boundary contributes a two-point team to the inner design. This permits separate actions on the two parts. The outer permutations need only preserve the outer pair requirements. With $h=0$ there is just one part.

For example, $(4,12)$ has three teams crossing into $H=\{54,\ldots,67\}$. The inner design has seven pairs. In local indices its teams are $\{i,i+7\}$ for $0\le i<7$. Translate $\{0,1,4,6\}$ modulo 14. Its six circular distances are exactly 1 through 6, so the translates supply every required inner pair once. The recipe maps the first three pairs to $\{54,57\},\{55,58\},\{56,59\}$, completing the three teams of five.

The two rows $(25,9)$ and $(15,13)$ share the same 695 outer blocks. Here $m=0$ and the 20 points in $H$ admit either ten pairs or four teams of five. This is group filling as in Construction 4.4 of Abel et al. with $u=0$.

## Finite verification

Run with Python 3.9 or later and the standard library.

```text
python replay.py --test
python exclusion.py
```

[replay.py](replay.py) checks the case list, partition, team sizes, number of blocks, distinctness of blocks, four distinct teams per block and all point degrees. For every unordered pair it compares the number of incident blocks to the indicator of membership in different teams. For each point the set consisting of that point and its missing neighbors must equal its team. The 17 schedules contain 10,702 blocks and 66,491 unordered pairs, of which 64,212 occur once and 2,279 are absent.

The script also rebuilds the lists and checks the developments by pair orbits. If a base contains $q>0$ pairs in a pair orbit $P$ and develops into $L$ distinct blocks, those blocks contribute $qL$ incidences in $P$. Transitivity makes the count constant on $P$. The test requires a unique contributing base and $qL=|P|$ for each required pair orbit in each part. The optional `--test` flag tests four corruptions per case, including an exchange of teammates between blocks that preserves all degrees and every block's set of teams.

### Additional check of the definite exclusion

For $(6,1)$ the count gives 20 blocks. The five points of the large team each occur four times and never together, so every block contains one of them. For each such point, deleting it from its four blocks gives a partition of the other twelve points into four triples. Each triple meets three different pair teams. Conversely, five such partitions covering the 60 required edges exactly once would give the design.

[exclusion.py](exclusion.py) labels the six teams $\{2i,2i+1\}$ for $0\le i<6$. It enumerates every admissible partition by choosing the two partners of the least unassigned point recursively, obtaining 4,960 partitions. Starting with all 60 edges uncovered, it takes the first uncovered edge in lexicographic order and branches over every partition covering it that uses only uncovered edges. Every possible completion must appear in one of those branches. The node counts at depths zero through five are `[1, 992, 89472, 269632, 19616, 0]`, so no cover exists.


