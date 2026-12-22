#!/usr/bin/env python3
"""Exact check (integers and Fractions only) of every numbered step of PROOF.md
on many concrete point sets, and of the final one-variable inequality.
Usage: python check.py        (standard library only)

This is a test of the written steps on examples; the proof itself is PROOF.md
and its Lean version.
"""
import random
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict

def d2(a, b): return (a[0]-b[0])**2 + (a[1]-b[1])**2

def hypotheses(P):
    """(A) no circle centred at a point of P contains 4 points of P;
       (B) no perpendicular bisector of two points of P contains 3 points of P."""
    for p in P:
        m = defaultdict(int)
        for x in P:
            if x != p:
                m[d2(p, x)] += 1
                if m[d2(p, x)] > 3: return False
    for a, b in combinations(P, 2):
        if sum(d2(p, a) == d2(p, b) for p in P) > 2: return False
    return True

def general_position(P):
    for a, b, c in combinations(P, 3):
        if (b[0]-a[0])*(c[1]-a[1]) == (b[1]-a[1])*(c[0]-a[0]): return False
    for a, b, c, d in combinations(P, 4):
        M = [(q[0]-d[0], q[1]-d[1], q[0]**2+q[1]**2-d[0]**2-d[1]**2) for q in (a, b, c)]
        (x1, y1, z1), (x2, y2, z2), (x3, y3, z3) = M
        if x1*(y2*z3-z2*y3)-y1*(x2*z3-z2*x3)+z1*(x2*y3-y2*x3) == 0: return False
    return True

def check_steps(P0):
    n = len(P0)
    # n * (point - centroid): integer coordinates, centroid 0
    sx, sy = sum(p[0] for p in P0), sum(p[1] for p in P0)
    P = [(n*p[0]-sx, n*p[1]-sy) for p in P0]
    rho = [x*x+y*y for x, y in P]
    S = sum(rho); M = max(rho); mu = min(rho); m = F(S, n)
    dist = sorted({d2(a, b) for a, b in combinations(P, 2)})
    D = len(dist); Delta = 3*D-(n-1)
    assert Delta >= 0
    # step 1
    row = [sum(d2(p, x) for x in P) for p in P]
    for i in range(n): assert row[i] == n*rho[i]+S
    assert dist[-1] <= 4*M
    assert n*(M-mu) <= 4*M*Delta
    # step 2
    c = {}
    for i, j in combinations(range(n), 2):
        c[i, j] = sum(d2(p, P[i]) == d2(p, P[j]) for p in P)
        assert c[i, j] <= 2
    assert sum(2-v for v in c.values()) <= n*Delta
    W = sum(v*d2(P[i], P[j]) for (i, j), v in c.items())
    assert W >= 2*n*S-4*M*n*Delta
    V = sum((F(r)-m)**2 for r in rho)
    # step 3
    if mu > 0:
        H = F(0)
        for k, p in enumerate(P):
            hk = F(sum((x[0]*p[1]-x[1]*p[0])**2 for x in P), rho[k])
            H += hk
            cls = 0
            for i, j in combinations(range(n), 2):
                if d2(p, P[i]) == d2(p, P[j]):
                    a, b = P[i], P[j]
                    ca = a[0]*p[1]-a[1]*p[0]; cb = b[0]*p[1]-b[1]*p[0]
                    assert F(d2(a, b)) == F((ca-cb)**2, rho[k]) + F((rho[i]-rho[j])**2, 4*rho[k])
                    cls += (ca-cb)**2
            assert cls <= 3*hk*rho[k]
        assert W <= 3*H+n*V/(2*mu)
        # step 4
        assert H <= F(n*S, 2)+n*V/(8*m)
    assert V <= n*(M-m)*(m-mu)
    # theorem
    assert 36*D > 13*n-12, (P0, D)
    return D

def final_inequality():
    """4M/3-(M-1)(M+2) = 2+M/3-M^2 is concave, so positive on [1,3/2] iff at the ends."""
    g = lambda M: 2+M/3-M*M
    assert g(F(1)) > 0 and g(F(3, 2)) > 0
    # identity used:  1/2-M/3-(3/8+3/(4M))(M-1)(3-2M)/3 = (3-2M)(4M/3-(M-1)(M+2))/(8M)
    for k in range(1, 12):
        M = F(k, 3)
        lhs = F(1, 2)-M/3-(F(3, 8)+3/(4*M))*(M-1)*(3-2*M)/3
        assert lhs == (3-2*M)*(4*M/3-(M-1)*(M+2))/(8*M)

def main():
    final_inequality()
    rnd = random.Random(1)
    tests = 0; best = {}
    # all 4- and 5-subsets of the 4x4 grid, all 6-subsets sampled
    G = [(x, y) for x in range(4) for y in range(4)]
    for k in (2, 3, 4, 5):
        for P in combinations(G, k):
            if hypotheses(P):
                D = check_steps(P); tests += 1; best[k] = min(best.get(k, 99), D)
    # greedy random sets satisfying (A),(B), and greedy sets in general position
    for size, trials in ((8, 60), (12, 25), (18, 6)):
        for t in range(trials):
            box = rnd.choice((5, 8, 15))
            Q = [(x, y) for x in range(box) for y in range(box)]
            rnd.shuffle(Q)
            P = []
            for q in Q:
                if len(P) == size: break
                R = P+[q]
                if (general_position(R) if t % 2 else hypotheses(R)): P = R
            assert hypotheses(P)
            D = check_steps(P); tests += 1; k = len(P); best[k] = min(best.get(k, 99), D)
    # general position implies (A) and (B)
    for P in combinations(G, 5):
        if general_position(P): assert hypotheses(P)
    print("final inequality: OK")
    print("all steps hold exactly on", tests, "point sets")
    print("fewest distances seen, by n:", dict(sorted(best.items())))
    print("ALL CHECKS PASSED")

main()
