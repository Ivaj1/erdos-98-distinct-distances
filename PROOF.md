# Erdős Problem 98: every n points in general position determine more than (13n − 12)/36 distinct distances

h(n) is the least number of distinct distances determined by n points of the plane with no three on
a line and no four on a circle. Problem 98 asks whether h(n)/n → ∞. That stays open. This note
improves the constant in the known linear lower bound, with a proof that needs no computation.

## Statement

**Theorem.** Let n ≥ 2 and let P be a set of n points in ℝ² such that

- (A) no circle centred at a point of P contains four points of P, and
- (B) no perpendicular bisector of two different points of P contains three points of P.

Then the number D of distinct distances between different points of P satisfies

> D > (13n − 12)/36 = (n − 1)/3 + n/36.

If no three points of P are collinear and no four are concyclic, then (A) and (B) hold. Hence
**h(n) > (13n − 12)/36 for every n ≥ 2**, and liminf h(n)/n ≥ 13/36 = 1/3 + 1/36.

## What was known

- (n − 1)/3: from (A) alone, since each point has at most 3 others at each distance. Erdős, Hickerson and Pach (Amer. Math. Monthly 96, 1989)
  credit this bound to Szemerédi, according to the thread of Problem 98 at erdosproblems.com. It also follows from (B) alone, by counting
  isosceles triangles.
- A. McKenna, October 2026 preprint, doi:10.5281/zenodo.23680960: D > (1/3 + 1/40)n for n ≥ 10⁴, in
  general position. The proof uses a linear-programming certificate with 60 cases, checked in Lean.
  It also starts from the fact that the points lie in a thin annulus about their centroid (step 1).
- K. Bhowmick, preprint of November 2026, HAL hal-05864246, listed as D > (1/3 + 1/4400)n when only collinear triples are forbidden. We know it only
  from a search result.
- Puniru, github.com/Puniru01/erdos-1082-note (16 December 2026, on Problem 1082), assuming only that no three points are collinear: D > 0.345n for n ≥ 4 and
  D > 0.35n for n ≥ 510000. These constants are smaller than 13/36 = 0.3611…, under a weaker hypothesis. The same repository has a working paper that proposes a proof
  of D ≥ ⌊n/2⌋ for all sufficiently large n, without a value for "sufficiently large", using ideas of Yifei Wang (hexagonmath 2612.02041), and asks for an
  independent check. **If it is correct, it supersedes the theorem of this note for large n**; what then remains here is an explicit bound for every n ≥ 2 with a
  short proof and a Lean verification. We learned of this work after the first version of this note and have not checked it.
- P. Ágoston and K. Bhowmick, arXiv:2611.25148: D ≥ ⌊n/3⌋ + 1, no three collinear.
- The thread of Problem 98 at erdosproblems.com: D ≥ min(⌊n/2⌋, ⌈(n − 1)/3⌉ + 1) (an argument of D. Weisenberg, in the form quoted by sallerk), and the
  exact values h(n) = n − 2 for 3 ≤ n ≤ 7 (sallerk).
- Two 2026 works on the stronger question about distances from a single point claim that some point (R. M. Wijaya, doi:10.5281/zenodo.25177758, on Problem 654), or
  an average point (github.com/1337isnot1337/solved-conjectures, issue 910), sees more than (1/3 + c)n distances for large n, with a constant c > 0 that is not computed. That
  would also give D > (1/3 + c)n for large n. We have not checked them.
- Upper bounds: h(n) < n exp(c√log n) (Erdős, Füredi, Pach and Ruzsa 1993).

Here 1/36 > 1/40, the bound holds for every n ≥ 2, and the proof is one page. It is larger than
(1/3 + 1/40)n for every n > 120 (McKenna states the bound for n ≥ 10⁴). None of the preprints above is used in the proof.

## Proof

Put the centroid of P at the origin O. Write ρ_x = |x|² for x ∈ P, S = Σρ_x, m = S/n,
M = max ρ_x, μ = min ρ_x, V = Σ(ρ_x − m)². Since n ≥ 2, M > 0. Let d_1 < … < d_D be the distances
of P, and let m_p(k) be the number of points of P at distance d_k from p. By (A), m_p(k) ≤ 3, and
Σ_k m_p(k) = n − 1 for every p. Put

  Δ = 3D − (n − 1) = Σ_k (3 − m_p(k)) ≥ 0  (the same value for every p),  δ = Δ/n.

The theorem says δ > 1/12. **Suppose δ ≤ 1/12.**

**Step 1 (thin annulus).** As Σx = 0, Σ_x |x − p|² = nρ_p + S. For p, q ∈ P,

  n(ρ_p − ρ_q) = Σ_k (m_p(k) − m_q(k)) d_k² ≤ Σ_k (3 − m_q(k)) d_k² ≤ Δ d_D² ≤ 4MΔ,

because |x − y|² ≤ 2ρ_x + 2ρ_y ≤ 4M. So **M − μ ≤ 4Mδ** ≤ M/3. In particular μ ≥ 2M/3 > 0.

**Step 2 (lower bound).** For a pair {a, b} let c(ab) be the number of p ∈ P with |pa| = |pb|. By (B),
c(ab) ≤ 2. Counting by the apex p, Σ_pairs c(ab) = Σ_p Σ_k C(m_p(k), 2). For t ∈ {0,1,2,3},
C(t,2) ≥ 2t − 3 = t − (3 − t), so this is at least n(n − 1 − Δ), and therefore
Σ_pairs (2 − c(ab)) ≤ nΔ. Since Σ_pairs |a − b|² = nS and |a − b|² ≤ 4M,

  W := Σ_pairs c(ab)|a − b|² ≥ 2nS − 4MnΔ.  (1)

**Step 3 (upper bound).** Fix p. For x ∈ P let h_x be the signed distance from x to the line Op. If
|pa| = |pb|, then from |a|² = |p|² + 2(a − p)·p + |a − p|² the components of a and b along Op differ by
(ρ_a − ρ_b)/(2|p|), so

  |a − b|² = (h_a − h_b)² + (ρ_a − ρ_b)²/(4ρ_p).

For t ≤ 3 real numbers, Σ_{i<j}(h_i − h_j)² = tΣh_i² − (Σh_i)² ≤ 3Σh_i². Apply this to the points at
distance d_k from p, sum over k and then over p. With H = Σ_p Σ_x h_x²,

  W ≤ 3H + (1/(4μ)) Σ_pairs c(ab)(ρ_a − ρ_b)² ≤ 3H + nV/(2μ),  (2)

because c ≤ 2 and Σ_pairs (ρ_a − ρ_b)² = nV.

**Step 4 (second harmonic).** Let θ_x be the argument of x (all x ≠ 0 since μ > 0). Then
h_x² = ρ_x sin²(θ_x − θ_p) = ρ_x(1 − cos 2(θ_x − θ_p))/2. With B = Σ_x e^{2iθ_x} and
E = Σ_x (ρ_x − m)e^{2iθ_x} we have Σ_x ρ_x e^{2iθ_x} = mB + E, so

  H = ½(nS − Re((mB + E)B̄)) ≤ ½nS + |E|²/(8m) ≤ ½nS + nV/(8m),  (3)

using m|B|² − |E||B| ≥ −|E|²/(4m) and |E|² ≤ nV (Cauchy–Schwarz).

**Step 5 (conclusion).** Scale so that m = 1, that is S = n, and put v = V/n. By (1), (2), (3),
2n² − 4Mδn² ≤ (3/2)n² + (3/8)vn² + vn²/(2μ), that is

  1/2 ≤ 4Mδ + v(3/8 + 1/(2μ)).  (4)

Now 4Mδ ≤ M/3, μ ≥ 2M/3, and μ ≤ 1 ≤ M, so 1 ≤ M ≤ 3/2. From Σ(M − ρ_x)(ρ_x − μ) ≥ 0,
v ≤ (M − 1)(1 − μ) ≤ (M − 1)(3 − 2M)/3. So (4) gives

  0 ≥ 1/2 − M/3 − (3/8 + 3/(4M))(M − 1)(3 − 2M)/3 = (3 − 2M)·(4M/3 − (M − 1)(M + 2))/(8M).

The factor 4M/3 − (M − 1)(M + 2) = 2 + M/3 − M² is concave in M and equals 4/3 at M = 1 and 1/4 at
M = 3/2, so it is positive on [1, 3/2]. Hence M = 3/2. Then v ≤ 0, so all ρ_x are equal to 1 and
M = 1, a contradiction. ∎

**General position implies (A) and (B).** Four points of P on a circle are concyclic. Three points of
P on a perpendicular bisector are collinear.

## Remarks

- The regular n-gon satisfies (A) and (B) and has ⌊n/2⌋ distances, so under (A) and (B) the
  constant cannot be raised above 1/2.
- 13/36 is not claimed to be best possible. It is where this argument stops when the defect in (1)
  is bounded by its maximum 4M.

## Verification

- `lean/E98.lean`: Lean 4 (v4.37.1, Mathlib v4.37.1), no `sorry`, axioms propext, Classical.choice, Quot.sound. To check: `cd lean`, `lake exe cache get`, `lake build`.
  It is a statement about every point set; the last step to the function h of Formal Conjectures (an infimum) is not formalised. `E98.weak` is the theorem under (A), (B); `E98.main`
  is the theorem for no three collinear and no four cospherical points of `EuclideanSpace ℝ (Fin 2)`.
- `check.py`: standard library, exact arithmetic. It tests every numbered inequality and identity
  above on several thousand explicit integer point sets, and the final one-variable identity. It is a
  test of the steps on examples and not a proof.
