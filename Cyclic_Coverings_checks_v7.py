"""Finite consistency checks for Sections 2 and 6. Python 3, standard library only.
Run with python3 Cyclic_Coverings_checks_v7.py. No input files or network are used.
The arguments for arbitrary exponents and the limit arguments are not tested by enumeration.
"""
from itertools import permutations, product, combinations
from math import gcd

PERMS = tuple(permutations((0, 1, 2)))
IDENTITY = (0, 1, 2)
R = (2, 0, 1)
S = (1, 0, 2)
ACTIONS = tuple(s for s in PERMS if s != IDENTITY)


def require(check, detail):
    if not check:
        raise AssertionError(detail)


def vector(value, n):
    return divmod(value, n)


def action(value, perm, n):
    x, y = vector(value, n)
    tr = (x, y, (-x-y) % n)
    return tr[perm[0]]*n + tr[perm[1]]


def difference(value, perm, n):
    x, y = vector(value, n)
    tr = (x, y, (-x-y) % n)
    return ((tr[perm[0]]-x) % n)*n + (tr[perm[1]]-y) % n


def cyclic(a, b, n):
    return {((j*a) % n)*n + (j*b) % n for j in range(n)}


def count_cyclic_cover(values, n, prime):
    # In a p-plane, all cyclic subgroups containing a given nonzero
    # element lie over its primitive direction at its own precision.
    # Count the maximal required directions by marking all ancestors.
    covered = set()
    directions = set()
    for w in values:
        if not w:
            continue
        x, y = vector(w, n)
        common = gcd(x, y, n)
        x, y, m = x//common, y//common, n//common
        if x % prime:
            directions.add((m, 0, (y*pow(x, -1, m)) % m))
        else:
            directions.add((m, 1, (x*pow(y, -1, m)) % m))
    total = 0
    for m, chart, slope in sorted(directions, reverse=True):
        if (m, chart, slope) in covered:
            continue
        total += 1
        while m > 1:
            covered.add((m, chart, slope % m))
            m //= prime
    return total


def check_three(a):
    n = 3**a
    big = 3*n
    # Check the two summands in the translation part of [v r, u s].
    # The first line projects onto a complement of AD, so one only needs
    # three coset representatives in the first summand.
    b = {difference(q, R, big) for q in range(big*big)}
    require(len(b)*3 == big*big, ('index', a))
    require(all((z//big-z%big) % 3 == 0 for z in b), ('diagonal', a))
    line = {action(difference(q, S, big), R, big) for q in range(big)}
    require(len(line) == big and len({(z//big-z%big) % 3 for z in line}) == 3,
            ('commutator cosets', a))
    # As [v r, r] runs through AD, start at AD and use all five
    # nonidentity permutation differences at each step.
    nxt = {difference(t, s, big) for t in b for s in ACTIONS}
    require(all((t//big) % 3 == 0 and (t%big) % 3 == 0 for t in nxt),
            ('divisibility', a))
    values = {(t//big//3)*n+(t%big//3) for t in nxt}
    require(len(values) == n*n, ('first step', a))
    six = set().union(*(cyclic(x, y, n) for x, y in
                        [(1, -1), (1, 0), (0, 1), (2, -1), (-1, 2), (-1, -1)]))
    rotation_part = set(values)
    counts = []
    for j in range(1, max(1, 2*a-2)+2):
        require(values == six | rotation_part, ('value set', a, j))
        number = count_cyclic_cover(values, n, 3)
        d = a - (j-1)//2
        expected = (4 if j % 2 else 2)*3**(d-1) if d >= 2 else 6
        if a == 1:
            expected = 4
        require(number == expected, ('cover', a, j, number, expected))
        if a > 1:
            require((values == six) == (j >= 2*a-2), ('threshold', a, j))
            require(len(six) == 6*n-9, ('cardinality', a, j))
        counts.append(number)
        rotation_part = {difference(t, R, n) for t in rotation_part}
        values = {difference(t, s, n) for t in values for s in ACTIONS}
    print('a =', a, 'minimum covers including one step beyond threshold:', counts)


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def check_reflections():
    # Two integral realizations over Q_3 related by a change of lattice.
    for n in (9, 27, 81):
        for sign in (1, -1):
            def rotate(x):
                return (-x[0]-x[1], x[0])

            def reflect(x):
                return (sign*x[1], sign*x[0])

            def orbit(x):
                return (x, rotate(x), rotate(rotate(x)))

            root = (1, -sign)
            for v in product(range(n), repeat=2):
                if gcd(*v, 3) != 1:
                    continue
                rv = rotate(v)
                require(det(v, rv) % 9 != 0, ('rotation minor', n, sign, v))
                dv = (rv[0]-v[0], rv[1]-v[1])
                six = orbit(root) + orbit(dv)
                # Coincidence with a reflection line at precision n
                # forces fixation by a reflection at precision n/3.
                for i, w in enumerate(orbit(root)):
                    if det(w, dv) % n == 0:
                        require(any(all((u[j]-v[j]) % (n//3) == 0 for j in range(2))
                                    for u in orbit(reflect(v))), ('reflection', n, i, v))
                if n >= 27 and not any(all((u[j]-v[j]) % 3 == 0 for j in range(2))
                                       for u in orbit(reflect(v))):
                    require(all(det(u,w) % n for u,w in combinations(six,2)),
                            ('six directions', n, v))
    print('3-adic reflection tests at 9, 27 and 81 passed')


def check_four():
    for e in range(3, 10):
        n = 2**e
        space = set().union(*(cyclic(a,b,n) for a,b in
                            [(1,0), (0,1), (1,1), (1,-1)]))
        outputs = set()
        for swap, sign in product((False, True), (1, -1)):
            part = set()
            for w in space:
                x, y = vector(w, n)
                a, b = (y, x) if swap else (x, y)
                require((sign*a % n)*n + sign*b % n in space, ('invariance',e))
                part.add(((sign*a-x) % n)*n + (sign*b-y) % n)
            primitive = {z for z in part if gcd(*vector(z,n),2) == 1}
            require(count_cyclic_cover(primitive,n,2) <= 1, ('single map', e))
            outputs |= part
        require(count_cyclic_cover(outputs,n,2) == 4, ('Klein action', e))
    print('Klein four operator tests at 2^3 through 2^9 passed')


def small_permutation_groups():
    # Generate every subgroup by adjoining one generator at a time.
    # Reuse each generated subgroup's short generating list. All tuples
    # are zero-based. Index 0 is the identity element.
    from collections import Counter
    elements = list(permutations(range(5)))
    index = {x:i for i,x in enumerate(elements)}
    n = len(elements)
    mul = [[index[tuple(y[i] for i in x)] for y in elements] for x in elements]
    inv = [row.index(0) for row in mul]
    comm = [[mul[mul[inv[x]][inv[y]]][mul[x][y]] for y in range(n)] for x in range(n)]

    def generate(gens):
        result = {0}
        todo = [0]
        while todo:
            u = todo.pop()
            for g in gens:
                t = mul[u][g]
                if t not in result:
                    result.add(t)
                    todo.append(t)
        return frozenset(result)

    trivial = frozenset([0])
    found = {trivial: ()}
    queue = [trivial]
    while queue:
        h = queue.pop()
        seen = set(h)
        for g in range(n):
            if g in seen:
                continue
            gens = found[h]+(g,)
            k = generate(gens)
            # The other elements of H g H yield the same overgroup.
            seen.update(mul[mul[a][g]][b] for a in h for b in h)
            if k not in found:
                found[k] = gens
                queue.append(k)

    def bracket(h, k):
        return generate({comm[a][b] for a in h for b in k})

    counts = Counter()
    for h in found:
        d1 = bracket(h,h)
        d2 = bracket(d1,d1)
        d3 = bracket(d2,d2)
        if d2 == trivial:
            counts['metabelian'] += 1
        elif d3 == trivial:
            counts['length three'] += 1
            require((len(h),len(d1),len(d2)) == (24,12,4), 'S4 orders')
            require(bracket(d1,h) == d1 and bracket(d2,h) == d2, 'S4 action')
        else:
            require(d2 == d3 and len(d3) == 60, 'perfect residue')
            counts['insoluble'] += 1
    require(len(found) == 156 and counts['length three'] == 5, 'subgroup count')
    print('S5 subgroups:',len(found),dict(counts))


if __name__ == '__main__':
    for power in range(1, 6):
        check_three(power)
    check_reflections()
    check_four()
    small_permutation_groups()
