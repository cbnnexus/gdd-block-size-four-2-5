"""Exhaust the excluded type 2^6 5^1 via parallel classes of triples."""
from itertools import combinations


def main():
    # Points 2i and 2i+1 form a pair team. A bit represents a required edge.
    edges = [(a, b) for a, b in combinations(range(12), 2) if a//2 != b//2]
    bits = {e: 1 << i for i, e in enumerate(edges)}
    full = (1 << len(edges)) - 1

    def partitions(left, mask):
        if not left:
            yield mask
            return
        a = left[0]
        for b, c in combinations(left[1:], 2):
            if a//2 == b//2 or b//2 == c//2:
                continue
            rest = [x for x in left[1:] if x != b and x != c]
            yield from partitions(rest, mask | bits[a, b] | bits[a, c] | bits[b, c])

    classes = list(partitions(list(range(12)), 0))
    print(len(edges), 'edges,', len(classes), 'parallel classes')
    cover = [0] * len(edges)
    for k, mask in enumerate(classes):
        for i in range(len(edges)):
            if mask & (1 << i):
                cover[i] |= 1 << k

    def compatible(mask):
        forbidden = 0
        while mask:
            bit = mask & -mask
            forbidden |= cover[bit.bit_length()-1]
            mask ^= bit
        return ((1 << len(classes)) - 1) ^ forbidden

    disjoint = [compatible(mask) for mask in classes]
    nodes = [0] * 6

    def possible(remaining, candidates, depth):
        nodes[depth] += 1
        if remaining == 0:
            return True
        i = (remaining & -remaining).bit_length()-1
        options = cover[i] & candidates
        while options:
            bit = options & -options
            k = bit.bit_length()-1
            if possible(remaining ^ classes[k], candidates & disjoint[k], depth+1):
                return True
            options ^= bit
        return False

    if possible(full, (1 << len(classes))-1, 0):
        raise ValueError('found an unexpected cover')
    print('Nodes by depth:', nodes)
    print('No cover by five parallel classes.')


if __name__ == '__main__':
    main()
