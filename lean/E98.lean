import Mathlib

/-! Lower bound 36 D > 13 n - 12 for the number D of distinct distances. -/

open Finset

namespace E98

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- squared distance -/
def sq (X Y : ι → ℝ) (i j : ι) : ℝ := (X i - X j) ^ 2 + (Y i - Y j) ^ 2

/-- squared norm -/
def rho (X Y : ι → ℝ) (i : ι) : ℝ := X i ^ 2 + Y i ^ 2

/-- the set of squared distances -/
noncomputable def U (X Y : ι → ℝ) : Finset ℝ :=
  (univ : Finset (ι × ι)).filter (fun z => z.1 ≠ z.2) |>.image (fun z => sq X Y z.1 z.2)

/-- number of points at squared distance u from p -/
noncomputable def mult (X Y : ι → ℝ) (p : ι) (u : ℝ) : ℕ :=
  (univ.filter (fun x => sq X Y p x = u)).card

/-- final numerical contradiction, normalised to mean 1 -/
lemma scalar1 {M μ v δ : ℝ} (hM : 1 ≤ M) (hμ : μ ≤ 1) (hδ : δ ≤ 1 / 12) (hv0 : 0 ≤ v)
    (h2 : M - μ ≤ 4 * M * δ) (hv : v ≤ (M - 1) * (1 - μ)) (hvM : v = 0 → M = 1)
    (hmain : 1 / 2 ≤ 4 * M * δ + v * (3 / 8) + v / (2 * μ)) : False := by
  have h3 : 4 * M * δ ≤ M / 3 := by nlinarith
  have h4 : 2 * M / 3 ≤ μ := by linarith
  have h5 : M ≤ 3 / 2 := by linarith
  have h6 : v / (2 * μ) ≤ v * (3 / (4 * M)) := by
    have : v * (3 / (4 * M)) = v / (4 * M / 3) := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left hv0 (by linarith) (by linarith)
  have h7 : v ≤ (M - 1) * (3 - 2 * M) / 3 := by nlinarith
  have h8 : 3 / (4 * M) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h9 : v * (3 / (4 * M)) ≤ v * (3 / 4) := mul_le_mul_of_nonneg_left h8 hv0
  have h9' : v * (3 / (4 * M)) * (4 * M) = 3 * v := by field_simp
  -- (1/2 - M/3) = (3-2M)/6 ≤ v (3/8 + 3/(4M))
  have h10 : (3 - 2 * M) / 6 * (8 * M) ≤ v * (3 * M + 6) := by
    have : (3 - 2 * M) / 6 ≤ v * (3 / 8) + v * (3 / (4 * M)) := by linarith
    have := mul_le_mul_of_nonneg_right this (by linarith : (0:ℝ) ≤ 8 * M)
    nlinarith
  have h11 : v * (3 * M + 6) ≤ (M - 1) * (3 - 2 * M) / 3 * (3 * M + 6) :=
    mul_le_mul_of_nonneg_right h7 (by linarith)
  -- so (3-2M) * (4M/3 - (M-1)(M+2)) ≤ 0
  have h12 : (3 - 2 * M) * (4 * M / 3 - (M - 1) * (M + 2)) ≤ 0 := by nlinarith
  have h13 : 0 < 4 * M / 3 - (M - 1) * (M + 2) := by nlinarith
  have h14 : 3 - 2 * M ≤ 0 := by
    by_contra h; push Not at h; nlinarith [mul_pos h h13]
  have h15 : M = 3 / 2 := by linarith
  have h16 : v = 0 := by rw [h15] at h7; linarith
  linarith [hvM h16]

lemma scalar {m M μ v δ : ℝ} (hm : 0 < m) (hM : m ≤ M) (hμ : μ ≤ m) (hδ : δ ≤ 1 / 12)
    (hv0 : 0 ≤ v) (hμ0 : 0 < μ)
    (h2 : M - μ ≤ 4 * M * δ) (hv : v ≤ (M - m) * (m - μ)) (hvM : v = 0 → M = m)
    (hmain : m / 2 ≤ 4 * M * δ + v / m * (3 / 8) + v / (2 * μ)) : False := by
  refine scalar1 (M := M / m) (μ := μ / m) (v := v / m ^ 2) (δ := δ) ?_ ?_ hδ (by positivity)
    ?_ ?_ ?_ ?_
  · rwa [le_div_iff₀ hm, one_mul]
  · rwa [div_le_iff₀ hm, one_mul]
  · have : M / m - μ / m = (M - μ) / m := by ring
    rw [this, div_le_iff₀ hm]
    have : 4 * (M / m) * δ * m = 4 * M * δ := by field_simp
    linarith
  · have : (M / m - 1) * (1 - μ / m) = ((M - m) * (m - μ)) / m ^ 2 := by field_simp
    rw [this]; exact div_le_div_of_nonneg_right hv (by positivity)
  · intro h
    have : v = 0 := by
      rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h (by positivity)
    rw [hvM this]; field_simp
  · have := div_le_div_of_nonneg_right hmain hm.le
    have e1 : m / 2 / m = 1 / 2 := by field_simp
    have e2 : (4 * M * δ + v / m * (3 / 8) + v / (2 * μ)) / m
        = 4 * (M / m) * δ + v / m ^ 2 * (3 / 8) + v / m ^ 2 / (2 * (μ / m)) := by
      field_simp
    linarith

section
variable (X Y : ι → ℝ)

lemma sq_nonneg' (i j : ι) : 0 ≤ sq X Y i j := by unfold sq; positivity

lemma sq_le (i j : ι) : sq X Y i j ≤ 2 * rho X Y i + 2 * rho X Y j := by
  unfold sq rho; nlinarith [sq_nonneg (X i + X j), sq_nonneg (Y i + Y j)]

variable {X Y}
variable (inj : ∀ i j, sq X Y i j = 0 → i = j)
include inj

lemma U_pos {u : ℝ} (hu : u ∈ U X Y) : 0 < u := by
  unfold U at hu
  simp only [mem_image, mem_filter, mem_univ, true_and] at hu
  obtain ⟨z, hz, rfl⟩ := hu
  exact lt_of_le_of_ne (sq_nonneg' X Y _ _) (fun h => hz (inj _ _ h.symm))

omit inj in
lemma mem_U {i j : ι} (h : i ≠ j) : sq X Y i j ∈ U X Y := by
  unfold U
  exact mem_image.2 ⟨(i, j), by simp [h], rfl⟩

/-- fibre decomposition over the common list of distances -/
lemma sum_fibre (p : ι) (f : ι → ℝ) (hf : f p = 0) :
    ∑ x, f x = ∑ u ∈ U X Y, ∑ x with sq X Y p x = u, f x := by
  classical
  have h1 : ∑ x, f x = ∑ x ∈ univ.erase p, f x := by
    rw [← add_sum_erase univ f (mem_univ p), hf, zero_add]
  rw [h1, ← sum_fiberwise_of_maps_to (s := univ.erase p) (t := U X Y) (g := fun x => sq X Y p x)
    (fun x hx => mem_U (ne_of_mem_erase hx).symm)]
  refine sum_congr rfl fun u hu => ?_
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    have := U_pos inj hu
    have h0 : sq X Y x x = 0 := by simp [sq]
    linarith

lemma sum_mult (p : ι) : ∑ u ∈ U X Y, (mult X Y p u : ℝ) = Fintype.card ι - 1 := by
  classical
  have := sum_fibre inj p (fun x => if x = p then 0 else 1) (by simp)
  have h2 : ∑ x, (if x = p then (0:ℝ) else 1) = Fintype.card ι - 1 := by
    have : ∀ x, (if x = p then (0:ℝ) else 1) = 1 - (if x = p then 1 else 0) := by
      intro x; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    simp
  rw [h2] at this
  rw [this]
  refine sum_congr rfl fun u hu => ?_
  rw [mult, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' : sq X Y p x = u := (mem_filter.1 hx).2
  have : x ≠ p := by
    rintro rfl
    have := U_pos inj hu
    have h0 : sq X Y x x = 0 := by simp [sq]
    linarith
  simp [this]

lemma sum_sq_eq (p : ι) : ∑ x, sq X Y p x = ∑ u ∈ U X Y, (mult X Y p u : ℝ) * u := by
  rw [sum_fibre inj p (fun x => sq X Y p x) (by simp [sq])]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl (fun x hx => (mem_filter.1 hx).2), sum_const, nsmul_eq_mul, mult]

variable (hA : ∀ p, ∀ u ∈ U X Y, mult X Y p u ≤ 3)
include hA

/-- step (2): all points are at nearly the same distance from the centroid -/
lemma annulus_aux {K : ℝ} (hK : ∀ u ∈ U X Y, u ≤ K) (p q : ι) :
    ∑ x, sq X Y p x - ∑ x, sq X Y q x ≤ (3 * (U X Y).card - (Fintype.card ι - 1)) * K := by
  rw [sum_sq_eq inj p, sum_sq_eq inj q, ← sum_mult inj q]
  have e : (3 * ((U X Y).card : ℝ) - ∑ u ∈ U X Y, (mult X Y q u : ℝ)) * K
      = ∑ u ∈ U X Y, (3 - (mult X Y q u : ℝ)) * K := by
    rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  rw [e, ← sum_sub_distrib]
  refine sum_le_sum fun u hu => ?_
  have h1 : (mult X Y p u : ℝ) ≤ 3 := by exact_mod_cast hA p u hu
  have h2 : (mult X Y q u : ℝ) ≤ 3 := by exact_mod_cast hA q u hu
  have h3 := U_pos inj hu
  have h4 := hK u hu
  nlinarith [mul_le_mul_of_nonneg_right h1 h3.le,
    mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 3 - (mult X Y q u : ℝ))]

omit hA in
lemma eq_dist_ne {p a b : ι} (h : sq X Y p a = sq X Y p b) (hab : a ≠ b) : a ≠ p ∧ b ≠ p := by
  have h0 : sq X Y p p = 0 := by simp [sq]
  constructor
  · rintro rfl
    exact hab (inj _ _ (by rw [← h, h0]))
  · rintro rfl
    exact hab (inj _ _ (by rw [h, h0])).symm

/-- step (3): for each apex p, the number of ordered pairs a ≠ b with pa = pb -/
lemma apex_count (p : ι) :
    2 * (2 * ((Fintype.card ι : ℝ) - 1) - 3 * (U X Y).card)
      ≤ ∑ a, ∑ b, if a ≠ b ∧ sq X Y p a = sq X Y p b then (1:ℝ) else 0 := by
  classical
  have e1 : ∀ a, (∑ b, if a ≠ b ∧ sq X Y p a = sq X Y p b then (1:ℝ) else 0)
      = if a = p then 0 else (mult X Y p (sq X Y p a) : ℝ) - 1 := by
    intro a
    split_ifs with hap
    · refine sum_eq_zero fun b _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact (eq_dist_ne inj h2 h1).1 hap
    · have : ∀ b, (if a ≠ b ∧ sq X Y p a = sq X Y p b then (1:ℝ) else 0)
          = (if sq X Y p b = sq X Y p a then 1 else 0) - (if b = a then 1 else 0) := by
        intro b
        by_cases hb : b = a
        · subst hb; simp
        · have hb' : a ≠ b := fun h => hb h.symm
          simp [hb, hb', eq_comm]
      simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      congr 1
      rw [mult, sum_boole]
  simp only [e1]
  rw [sum_fibre inj p _ (by simp)]
  have e2 : 2 * (2 * ((Fintype.card ι : ℝ) - 1) - 3 * (U X Y).card)
      = ∑ u ∈ U X Y, 2 * (2 * (mult X Y p u : ℝ) - 3) := by
    rw [← sum_mult inj p, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  rw [e2]
  refine sum_le_sum fun u hu => ?_
  have : ∑ x with sq X Y p x = u, (if x = p then (0:ℝ) else (mult X Y p (sq X Y p x) : ℝ) - 1)
      = mult X Y p u * ((mult X Y p u : ℝ) - 1) := by
    rw [sum_congr rfl (g := fun _ => (mult X Y p u : ℝ) - 1), sum_const, nsmul_eq_mul, mult]
    intro x hx
    have hx' : sq X Y p x = u := (mem_filter.1 hx).2
    have : x ≠ p := by
      rintro rfl
      have := U_pos inj hu
      have h0 : sq X Y x x = 0 := by simp [sq]
      linarith
    rw [if_neg this, hx']
  rw [this]
  have h3 := hA p u hu
  interval_cases (mult X Y p u) <;> norm_num

/-- step (5): positive semidefiniteness on the classes of a pin -/
lemma class_sum (p : ι) (h : ι → ℝ) :
    ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then (h a - h b) ^ 2 else 0) ≤ 6 * ∑ a, h a ^ 2 := by
  classical
  have hdeg : ∀ a, ∑ b, (if sq X Y p a = sq X Y p b then (1:ℝ) else 0) ≤ 3 := by
    intro a
    have e : ∑ b, (if sq X Y p a = sq X Y p b then (1:ℝ) else 0) = mult X Y p (sq X Y p a) := by
      rw [mult, sum_boole]; simp only [eq_comm]
    rw [e]
    by_cases hap : a = p
    · subst hap
      have h0 : sq X Y a a = 0 := by simp [sq]
      have : mult X Y a (sq X Y a a) ≤ 1 := by
        rw [mult, card_le_one]
        intro x hx y hy
        rw [mem_filter, h0] at hx hy
        rw [← inj _ _ hx.2, ← inj _ _ hy.2]
      have h3 : mult X Y a (sq X Y a a) ≤ 3 := by omega
      exact_mod_cast h3
    · exact_mod_cast hA p _ (mem_U (Ne.symm hap))
  have hpsd : 0 ≤ ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h a * h b else 0) := by
    have e : ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h a * h b else 0)
        = ∑ u ∈ univ.image (fun a => sq X Y p a), (∑ a with sq X Y p a = u, h a) ^ 2 := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image (fun a => sq X Y p a))
        (g := fun a => sq X Y p a) (fun a ha => mem_image_of_mem _ ha)]
      refine sum_congr rfl fun u _ => ?_
      rw [pow_two, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      have ha' : sq X Y p a = u := (mem_filter.1 ha).2
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun b _ => ?_
      rw [ha']; simp only [eq_comm]
    rw [e]; positivity
  have e : ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then (h a - h b) ^ 2 else 0)
      = 2 * ∑ a, h a ^ 2 * ∑ b, (if sq X Y p a = sq X Y p b then (1:ℝ) else 0)
        - 2 * ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h a * h b else 0) := by
    have s1 : ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h b ^ 2 else 0)
        = ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h a ^ 2 else 0) := by
      rw [sum_comm]; simp only [eq_comm]
    have s2 : ∑ a, h a ^ 2 * ∑ b, (if sq X Y p a = sq X Y p b then (1:ℝ) else 0)
        = ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h a ^ 2 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have s3 : ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then (h a - h b) ^ 2 else 0)
        = ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h a ^ 2 else 0)
          + ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h b ^ 2 else 0)
          - 2 * ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then h a * h b else 0) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [s3, s1, s2]; ring
  rw [e]
  have : ∑ a, h a ^ 2 * ∑ b, (if sq X Y p a = sq X Y p b then (1:ℝ) else 0)
      ≤ ∑ a, h a ^ 2 * 3 :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hdeg a) (sq_nonneg _)
  rw [← sum_mul] at this
  linarith

end
end E98

namespace E98
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- step (6): the second harmonic -/
lemma harmonic (X Y : ι → ℝ) (m : ℝ) (hm : 0 < m) (hρ : ∀ i, 0 < rho X Y i)
    (hS : ∑ i, rho X Y i = Fintype.card ι * m) :
    ∑ p, (∑ x, (X x * Y p - Y x * X p) ^ 2) / rho X Y p
      ≤ (Fintype.card ι : ℝ) ^ 2 * m / 2
        + Fintype.card ι * (∑ i, (rho X Y i - m) ^ 2) / (8 * m) := by
  classical
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hN
  set C : ι → ℝ := fun i => (X i ^ 2 - Y i ^ 2) / rho X Y i with hC
  set S : ι → ℝ := fun i => (2 * X i * Y i) / rho X Y i with hSd
  have hCS : ∀ i, C i ^ 2 + S i ^ 2 = 1 := by
    intro i
    have := (hρ i).ne'
    simp only [hC, hSd]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    unfold rho; ring
  have key : ∀ p x, (X x * Y p - Y x * X p) ^ 2 / rho X Y p
      = (rho X Y x - (rho X Y x * C x * C p + rho X Y x * S x * S p)) / 2 := by
    intro p x
    have h1 := (hρ p).ne'
    have h2 := (hρ x).ne'
    simp only [hC, hSd]
    field_simp
    unfold rho; ring
  set B1 := ∑ i, C i
  set B2 := ∑ i, S i
  set E1 := ∑ i, (rho X Y i - m) * C i with hE1
  set E2 := ∑ i, (rho X Y i - m) * S i with hE2
  set V := ∑ i, (rho X Y i - m) ^ 2 with hV
  have hA1 : ∑ i, rho X Y i * C i = m * B1 + E1 := by
    rw [hE1, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have hA2 : ∑ i, rho X Y i * S i = m * B2 + E2 := by
    rw [hE2, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have hE : E1 ^ 2 + E2 ^ 2 ≤ N * V := by
    have a1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι))
      (f := fun i => (rho X Y i - m) * C i)
    have a2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι))
      (f := fun i => (rho X Y i - m) * S i)
    rw [card_univ] at a1 a2
    have : N * V = N * ∑ i, ((rho X Y i - m) * C i) ^ 2 + N * ∑ i, ((rho X Y i - m) * S i) ^ 2 := by
      rw [← mul_add, ← sum_add_distrib, hV]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have := hCS i
      linear_combination (-(rho X Y i - m) ^ 2) * this
    rw [this]; exact add_le_add a1 a2
  have total : ∑ p, (∑ x, (X x * Y p - Y x * X p) ^ 2) / rho X Y p
      = (N * (N * m) - ((m * B1 + E1) * B1 + (m * B2 + E2) * B2)) / 2 := by
    have : ∀ p, (∑ x, (X x * Y p - Y x * X p) ^ 2) / rho X Y p
        = (N * m - ((m * B1 + E1) * C p + (m * B2 + E2) * S p)) / 2 := by
      intro p
      rw [sum_div, sum_congr rfl (fun x _ => key p x), ← sum_div, sum_sub_distrib, hS,
        sum_add_distrib, ← sum_mul, ← sum_mul, hA1, hA2]
    simp only [this]
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_add_distrib,
      ← mul_sum, ← mul_sum]
  rw [total]
  have h8 : N * V / (8 * m) * (8 * m) = N * V := by field_simp
  have : -((m * B1 + E1) * B1 + (m * B2 + E2) * B2) / 2 ≤ N * V / (8 * m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * m * B1 + E1), sq_nonneg (2 * m * B2 + E2)]
  linarith

/-- The core inequality, in coordinates with the centroid at the origin. -/
theorem core (X Y : ι → ℝ) (inj : ∀ i j, sq X Y i j = 0 → i = j)
    (hn : 2 ≤ Fintype.card ι) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (hA : ∀ p, ∀ u ∈ U X Y, mult X Y p u ≤ 3)
    (hB : ∀ a b, a ≠ b → (univ.filter (fun p => sq X Y p a = sq X Y p b)).card ≤ 2) :
    13 * Fintype.card ι < 36 * (U X Y).card + 12 := by
  classical
  by_contra hcon
  push Not at hcon
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hN
  set D : ℝ := (((U X Y).card : ℕ) : ℝ) with hD
  have hconR : 36 * D + 12 ≤ 13 * N := by rw [hN, hD]; exact_mod_cast hcon
  have hN2 : 2 ≤ N := by rw [hN]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set Δ : ℝ := 3 * D - (N - 1) with hΔ
  set m : ℝ := (∑ i, rho X Y i) / N with hmdef
  have hS : ∑ i, rho X Y i = N * m := by rw [hmdef]; field_simp
  have hρ0 : ∀ i, 0 ≤ rho X Y i := fun i => by unfold rho; positivity
  obtain ⟨i0, -, hi0⟩ := exists_max_image univ (rho X Y) univ_nonempty
  obtain ⟨j0, -, hj0⟩ := exists_min_image univ (rho X Y) univ_nonempty
  set M := rho X Y i0 with hM
  set μ := rho X Y j0 with hμ
  have hMle : ∀ i, rho X Y i ≤ M := fun i => hi0 i (mem_univ i)
  have hμle : ∀ i, μ ≤ rho X Y i := fun i => hj0 i (mem_univ i)
  have hmM : m ≤ M := by
    have : ∑ i, rho X Y i ≤ ∑ _i : ι, M := sum_le_sum fun i _ => hMle i
    rw [sum_const, card_univ, nsmul_eq_mul, hS] at this
    exact le_of_mul_le_mul_left this hN0
  have hμm : μ ≤ m := by
    have : ∑ _i : ι, μ ≤ ∑ i, rho X Y i := sum_le_sum fun i _ => hμle i
    rw [sum_const, card_univ, nsmul_eq_mul, hS] at this
    exact le_of_mul_le_mul_left this hN0
  have hM0 : 0 < M := by
    rcases (hρ0 i0).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
      apply hab
      apply inj
      have h1 := sq_le X Y a b
      have h2 := hMle a
      have h3 := hMle b
      have h4 := sq_nonneg' X Y a b
      linarith
  -- row sums
  have row : ∀ p, ∑ x, sq X Y p x = N * rho X Y p + N * m := by
    intro p
    have : ∀ x, sq X Y p x = rho X Y p + rho X Y x - (2 * X p) * X x - (2 * Y p) * Y x := by
      intro x; unfold sq rho; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, hX, hY, hS, sum_const,
      card_univ, nsmul_eq_mul]
    ring
  have s4 : ∀ a b, sq X Y a b ≤ 4 * M := fun a b => by
    linarith [sq_le X Y a b, hMle a, hMle b]
  have hK : ∀ u ∈ U X Y, u ≤ 4 * M := by
    intro u hu
    unfold U at hu
    simp only [mem_image, mem_filter, mem_univ, true_and] at hu
    obtain ⟨z, -, rfl⟩ := hu
    exact s4 _ _
  have ann : N * (M - μ) ≤ Δ * (4 * M) := by
    have := annulus_aux inj hA hK i0 j0
    rw [row, row] at this
    linarith
  have hΔN : Δ ≤ N / 12 := by rw [hΔ]; linarith
  have hμ0 : 0 < μ := by
    have : N * (M - μ) ≤ N / 12 * (4 * M) :=
      ann.trans (mul_le_mul_of_nonneg_right hΔN (by linarith))
    have : N * (M - μ) ≤ N * (M / 3) := by linarith
    have := le_of_mul_le_mul_left this hN0
    linarith
  have hm0 : 0 < m := lt_of_lt_of_le hμ0 hμm
  have hρ : ∀ i, 0 < rho X Y i := fun i => lt_of_lt_of_le hμ0 (hμle i)
  set V := ∑ i, (rho X Y i - m) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  set c : ι → ι → ℝ := fun a b => ∑ p, if sq X Y p a = sq X Y p b then (1:ℝ) else 0 with hc
  have hc2 : ∀ a b, a ≠ b → c a b ≤ 2 := by
    intro a b hab
    simp only [hc]
    rw [sum_boole]
    exact_mod_cast hB a b hab
  -- number of missing apexes
  have cnt : ∑ a, ∑ b, (if a ≠ b then 2 - c a b else 0) ≤ 2 * N * Δ := by
    have e1 : ∑ a, ∑ b, (if a ≠ b then c a b else 0)
        = ∑ p, ∑ a, ∑ b, if a ≠ b ∧ sq X Y p a = sq X Y p b then (1:ℝ) else 0 := by
      rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset ι))
        (f := fun p a => ∑ b, if a ≠ b ∧ sq X Y p a = sq X Y p b then (1:ℝ) else 0)]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      by_cases hab : a = b <;> simp [hab, hc]
    have e2 : N * (2 * (2 * (N - 1) - 3 * D)) ≤ ∑ a, ∑ b, (if a ≠ b then c a b else 0) := by
      rw [e1]
      have := sum_le_sum (s := (univ : Finset ι)) fun p _ => apex_count inj hA p
      rwa [sum_const, card_univ, nsmul_eq_mul] at this
    have e3 : ∑ a : ι, ∑ b : ι, (if a ≠ b then (2:ℝ) else 0) = 2 * N * (N - 1) := by
      have : ∀ a b : ι, (if a ≠ b then (2:ℝ) else 0) = 2 - (if a = b then 2 else 0) := by
        intro a b; by_cases h : a = b <;> simp [h]
      simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
        nsmul_eq_mul]
      ring
    have e4 : ∑ a, ∑ b, (if a ≠ b then 2 - c a b else 0)
        = ∑ a : ι, ∑ b : ι, (if a ≠ b then (2:ℝ) else 0)
          - ∑ a, ∑ b, (if a ≠ b then c a b else 0) := by
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [e4, e3, hΔ]; linarith
  -- lower bound for the weighted sum
  have low : 4 * N ^ 2 * m - 4 * M * (2 * N * Δ) ≤ ∑ a, ∑ b, c a b * sq X Y a b := by
    have t1 : ∑ a, ∑ b, 2 * sq X Y a b = 4 * N ^ 2 * m := by
      simp only [← mul_sum, row]
      rw [sum_add_distrib, ← mul_sum, hS, sum_const, card_univ, nsmul_eq_mul]; ring
    have t2 : ∑ a, ∑ b, (2 * sq X Y a b - c a b * sq X Y a b)
        ≤ ∑ a, ∑ b, 4 * M * (if a ≠ b then 2 - c a b else 0) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp [sq]
      · rw [if_pos hab]
        nlinarith [mul_le_mul_of_nonneg_right (s4 a b) (by linarith [hc2 a b hab] : 0 ≤ 2 - c a b)]
    simp only [sum_sub_distrib, ← mul_sum] at t2 t1
    have := mul_le_mul_of_nonneg_left cnt (by linarith : 0 ≤ 4 * M)
    linarith
  -- upper bound
  have varsum : ∑ a, ∑ b, (rho X Y a - rho X Y b) ^ 2 = 2 * N * V := by
    have z : ∑ i, (rho X Y i - m) = 0 := by
      rw [sum_sub_distrib, hS, sum_const, card_univ, nsmul_eq_mul]; ring
    have : ∀ a b, (rho X Y a - rho X Y b) ^ 2 = (rho X Y a - m) ^ 2 + (rho X Y b - m) ^ 2
        - (2 * (rho X Y a - m)) * (rho X Y b - m) := by intro a b; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, z, sum_const, card_univ,
      nsmul_eq_mul, mul_zero, sum_const_zero]
    rw [← hV]; ring
  have up1 : ∀ p, ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then sq X Y a b else 0)
      ≤ 6 * ((∑ x, (X x * Y p - Y x * X p) ^ 2) / rho X Y p)
        + ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then
            (rho X Y a - rho X Y b) ^ 2 / (4 * μ) else 0) := by
    intro p
    have h1 := class_sum inj hA p (fun x => X x * Y p - Y x * X p)
    have h2 := div_le_div_of_nonneg_right h1 (hρ p).le
    rw [mul_div_assoc] at h2
    refine le_trans ?_ (add_le_add_left h2 _)
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    split_ifs with h
    · have e : sq X Y a b = ((X a * Y p - Y a * X p) - (X b * Y p - Y b * X p)) ^ 2 / rho X Y p
          + (rho X Y a - rho X Y b) ^ 2 / (4 * rho X Y p) := by
        have hp := (hρ p).ne'
        have hd : 2 * ((X a - X b) * X p + (Y a - Y b) * Y p) = rho X Y a - rho X Y b := by
          unfold sq at h; unfold rho; linarith
        rw [← hd]
        field_simp
        unfold sq rho; ring
      rw [e]
      have : (rho X Y a - rho X Y b) ^ 2 / (4 * rho X Y p)
          ≤ (rho X Y a - rho X Y b) ^ 2 / (4 * μ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hμle p])
      linarith
    · simp
  have up : ∑ a, ∑ b, c a b * sq X Y a b
      ≤ 6 * (N ^ 2 * m / 2 + N * V / (8 * m)) + N * V / μ := by
    have swap : ∀ g : ι → ι → ℝ, ∑ a, ∑ b, c a b * g a b
        = ∑ p, ∑ a, ∑ b, (if sq X Y p a = sq X Y p b then g a b else 0) := by
      intro g
      rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset ι))
        (f := fun p a => ∑ b, if sq X Y p a = sq X Y p b then g a b else 0)]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      simp only [hc, sum_mul, ite_mul, one_mul, zero_mul]
    rw [swap]
    refine (sum_le_sum fun p _ => up1 p).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← swap (fun a b => (rho X Y a - rho X Y b) ^ 2 / (4 * μ))]
    have h1 := harmonic X Y m hm0 hρ hS
    have h2 : ∑ a, ∑ b, c a b * ((rho X Y a - rho X Y b) ^ 2 / (4 * μ)) ≤ N * V / μ := by
      have : ∑ a, ∑ b, c a b * ((rho X Y a - rho X Y b) ^ 2 / (4 * μ))
          ≤ ∑ a, ∑ b, (1 / (2 * μ)) * (rho X Y a - rho X Y b) ^ 2 := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        by_cases hab : a = b
        · subst hab; simp
        · have := mul_le_mul_of_nonneg_right (hc2 a b hab)
            (by positivity : 0 ≤ (rho X Y a - rho X Y b) ^ 2 / (4 * μ))
          refine this.trans (le_of_eq ?_)
          field_simp; ring
      refine this.trans (le_of_eq ?_)
      simp only [← mul_sum]
      rw [varsum]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 6)
    linarith
  -- Bhatia–Davis
  have bd : V ≤ N * ((M - m) * (m - μ)) := by
    have : 0 ≤ ∑ i, (M - rho X Y i) * (rho X Y i - μ) :=
      sum_nonneg fun i _ => mul_nonneg (by linarith [hMle i]) (by linarith [hμle i])
    have e : ∑ i, (M - rho X Y i) * (rho X Y i - μ) = N * ((M - m) * (m - μ)) - V := by
      have : ∀ i, (M - rho X Y i) * (rho X Y i - μ)
          = (M + μ - 2 * m) * rho X Y i - (rho X Y i - m) ^ 2 + (m ^ 2 - M * μ) := by
        intro i; ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hS, sum_const, card_univ,
        nsmul_eq_mul]
      rw [← hV]; ring
    linarith
  have hvM : V = 0 → M = m := by
    intro h
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (rho X Y i - m))).1 h i0 (mem_univ _)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  refine scalar (m := m) (M := M) (μ := μ) (v := V / N) (δ := Δ / N) hm0 hmM hμm ?_
    (by positivity) hμ0 ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ hN0]; linarith
  · have : 4 * M * (Δ / N) = Δ * (4 * M) / N := by ring
    rw [this, le_div_iff₀ hN0]; linarith
  · rw [div_le_iff₀ hN0]; linarith
  · intro h
    exact hvM (by rcases div_eq_zero_iff.1 h with h | h; exact h; exact absurd h hN0.ne')
  · have h := low.trans up
    have h' := div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2 * N ^ 2)
    have e1 : (4 * N ^ 2 * m - 4 * M * (2 * N * Δ)) / (2 * N ^ 2) = 2 * m - 4 * M * (Δ / N) := by
      field_simp; ring
    have e2 : (6 * (N ^ 2 * m / 2 + N * V / (8 * m)) + N * V / μ) / (2 * N ^ 2)
        = 3 / 2 * m + V / N / m * (3 / 8) + V / N / (2 * μ) := by
      field_simp; ring
    rw [e1, e2] at h'
    linarith

end E98

namespace E98
open Finset EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- number of distinct distances between different points of `P` -/
noncomputable def numDist (P : Finset ℝ²) : ℕ :=
  (P.offDiag.image (fun z => dist z.1 z.2)).card

/-- Weak hypotheses: (A) no circle centred at a point of `P` contains more than three points of
`P`; (B) no perpendicular bisector of two points of `P` contains more than two points of `P`. -/
theorem weak (P : Finset ℝ²) (hn : 2 ≤ P.card)
    (hA : ∀ p ∈ P, ∀ r : ℝ, 0 < r → (P.filter (fun x => dist p x = r)).card ≤ 3)
    (hB : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (P.filter (fun p => dist p a = dist p b)).card ≤ 2) :
    13 * P.card < 36 * numDist P + 12 := by
  classical
  set N : ℝ := ((P.card : ℕ) : ℝ) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast (by omega : P.card ≠ 0)
  set cx : ℝ := (∑ i : P, i.1 0) / N with hcx
  set cy : ℝ := (∑ i : P, i.1 1) / N with hcy
  set X : P → ℝ := fun i => i.1 0 - cx with hX
  set Y : P → ℝ := fun i => i.1 1 - cy with hY
  have hsq : ∀ i j : P, sq X Y i j = dist i.1 j.1 ^ 2 := by
    intro i j
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
    simp only [sq, hX, hY]; ring
  have hsqeq : ∀ i j k l : P, sq X Y i j = sq X Y k l ↔ dist i.1 j.1 = dist k.1 l.1 := by
    intro i j k l
    rw [hsq, hsq]
    exact ⟨fun h => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h, fun h => by rw [h]⟩
  have cardF : ∀ q : ℝ² → Prop, ∀ [DecidablePred q],
      ((univ : Finset P).filter (fun x => q x.1)).card = (P.filter q).card := by
    intro q _
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  have hU : (U X Y).card = numDist P := by
    have : U X Y = (P.offDiag.image (fun z => dist z.1 z.2)).image (fun t => t ^ 2) := by
      ext u
      simp only [U, mem_image, mem_filter, mem_univ, true_and, mem_offDiag, Prod.exists,
        exists_exists_and_eq_and]
      constructor
      · rintro ⟨a, b, hab, rfl⟩
        exact ⟨_, ⟨a.1, b.1, ⟨a.2, b.2, fun h => hab (Subtype.ext h)⟩, rfl⟩, (hsq a b).symm⟩
      · rintro ⟨t, ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩, rfl⟩
        exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h), hsq _ _⟩
    rw [this, numDist, card_image_of_injOn]
    intro s hs t ht hst
    have pos : ∀ s ∈ (P.offDiag.image (fun z => dist z.1 z.2)), 0 ≤ s := by
      intro s hs
      obtain ⟨z, -, rfl⟩ := mem_image.1 hs
      exact dist_nonneg
    exact (pow_left_inj₀ (pos s hs) (pos t ht) two_ne_zero).1 hst
  have key := core X Y ?_ (by simpa using hn) ?_ ?_ ?_ ?_
  · rw [hU] at key; simpa using key
  · intro i j h
    rw [hsq] at h
    exact Subtype.ext (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
  · simp only [hX, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hcx, ← hN]; field_simp; ring
  · simp only [hY, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hcy, ← hN]; field_simp; ring
  · intro p u hu
    unfold U at hu
    simp only [mem_image, mem_filter, mem_univ, true_and] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    unfold mult
    simp only [hsqeq]
    rw [cardF (fun x => dist p.1 x = dist z.1.1 z.2.1)]
    exact hA p.1 p.2 _ (dist_pos.2 fun h => hz (Subtype.ext h))
  · intro a b hab
    simp only [hsqeq]
    rw [cardF (fun p => dist p a.1 = dist p b.1)]
    exact hB a.1 a.2 b.1 b.2 fun h => hab (Subtype.ext h)

/-- **Theorem.** Every set of `n ≥ 2` points of the plane with no three collinear and no four
concyclic determines more than `(13 n - 12) / 36` distinct distances. -/
theorem main (P : Finset ℝ²) (hn : 2 ≤ P.card)
    (hcol : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c})
    (hcirc : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ Cospherical ({a, b, c, d} : Set ℝ²)) :
    13 * P.card < 36 * numDist P + 12 := by
  classical
  refine weak P hn ?_ ?_
  · intro p hp r hr
    by_contra h
    push Not at h
    obtain ⟨t, ht, ht4⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 ht4
    have ha := mem_filter.1 (ht (by simp : a ∈ ({a, b, c, d} : Finset ℝ²)))
    have hb := mem_filter.1 (ht (by simp : b ∈ ({a, b, c, d} : Finset ℝ²)))
    have hc := mem_filter.1 (ht (by simp : c ∈ ({a, b, c, d} : Finset ℝ²)))
    have hd := mem_filter.1 (ht (by simp : d ∈ ({a, b, c, d} : Finset ℝ²)))
    refine hcirc a ha.1 b hb.1 c hc.1 d hd.1 hab hac had hbc hbd hcd ⟨p, r, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [dist_comm]; exact ha.2
    · rw [dist_comm]; exact hb.2
    · rw [dist_comm]; exact hc.2
    · rw [dist_comm]; exact hd.2
  · intro a ha b hb hab
    by_contra h
    push Not at h
    obtain ⟨t, ht, ht3⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.1 ht3
    have h1 := mem_filter.1 (ht (by simp : p ∈ ({p, q, r} : Finset ℝ²)))
    have h2 := mem_filter.1 (ht (by simp : q ∈ ({p, q, r} : Finset ℝ²)))
    have h3 := mem_filter.1 (ht (by simp : r ∈ ({p, q, r} : Finset ℝ²)))
    refine hcol p h1.1 q h2.1 r h3.1 hpq hpr hqr ?_
    have hsub : ({p, q, r} : Set ℝ²) ⊆ AffineSubspace.perpBisector a b := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
      rcases hx with rfl | rfl | rfl
      · exact h1.2
      · exact h2.2
      · exact h3.2
    rw [collinear_iff_finrank_le_one]
    have hle : vectorSpan ℝ ({p, q, r} : Set ℝ²) ≤ (AffineSubspace.perpBisector a b).direction := by
      rw [← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_le.2 hsub)
    refine (Submodule.finrank_mono hle).trans ?_
    rw [AffineSubspace.direction_perpBisector]
    haveI : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨by simp⟩
    exact (Submodule.finrank_orthogonal_span_singleton
      (vsub_ne_zero.2 hab.symm)).le

end E98

#print axioms E98.weak
#print axioms E98.main
