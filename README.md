# Erdős Problem 98: more than (13n − 12)/36 distinct distances in general position

h(n) is the least number of distinct distances determined by n points in the plane with no three on a line and no four on a circle.

**Theorem.** h(n) > (13n − 12)/36 = (n − 1)/3 + n/36 for every n ≥ 2. So liminf h(n)/n ≥ 1/3 + 1/36.

The bound (n − 1)/3 is classical. The best explicit constant that we found before is 1/3 + 1/40 for n ≥ 10⁴ (A. McKenna, preprint of October 2026, with a linear-programming certificate). A working paper in github.com/Puniru01/erdos-1082-note (December 2026) proposes D ≥ ⌊n/2⌋ for all sufficiently large n when no three points are collinear, without an explicit starting value; if correct, it is stronger than our bound for large n (see PROOF.md). The proof here is one page and needs no computation. It uses only two consequences of general position: no circle centred at a point of the set contains
four of its points, and no perpendicular bisector of two points contains three.

This is a **partial result**: whether h(n)/n → ∞, the question of Problem 98, stays open.

- [PROOF.md](PROOF.md): the proof, and what was known.
- `lean/`: Lean 4 proof of the theorem for every finite point set (`E98.main`); only the last trivial step to h(n) as an infimum is not formalised (Lean 4.37.1, Mathlib v4.37.1), no `sorry`, only the axioms propext, Classical.choice, Quot.sound. To check: `cd lean`, `lake exe cache get`, `lake build`.
- `python check.py` (standard library, exact arithmetic, about a second) tests every step on explicit point sets.

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
