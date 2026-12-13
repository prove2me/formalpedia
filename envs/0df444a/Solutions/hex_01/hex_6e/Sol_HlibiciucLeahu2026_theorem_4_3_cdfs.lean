-- Prove2me | solution 1 for HlibiciucLeahu2026.theorem_4_3_cdfs
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T19:08:44.782826+00:00
-- url     : https://prove2.me/submissions/532be9c6-b4a3-4ea9-913d-737c1654ae4e

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace HlibiciucLeahu2026

/-- (2.7): totals, products and gaps are observed pathwise. -/
theorem eqn_2_7 (x y : ℝ) :
    x + y = min x y + max x y ∧ x * y = min x y * max x y ∧ |x - y| = max x y - min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    exact ⟨by ring, by ring, by ring⟩
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨by ring, by ring, rfl⟩

/-- (2.8): threshold counts are observed pathwise. -/
theorem eqn_2_8 (x y t : ℝ) :
    (if x ≤ t then (1 : ℕ) else 0) + (if y ≤ t then 1 else 0) =
      (if min x y ≤ t then 1 else 0) + (if max x y ≤ t then 1 else 0) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

/-- Theorem 4.1, uniqueness: a second factor of `R` is `A` or `-A` (global label interchange). -/
theorem theorem_4_1_unique (A B : ℝ → ℝ) (h : ∀ x y, B x * B y = A x * A y) :
    B = A ∨ B = -A := by
  by_cases hA : ∀ x, A x = 0
  · left
    funext x
    have hx := h x x
    rw [hA x, mul_zero] at hx
    rw [hA x]
    exact mul_self_eq_zero.mp hx
  · push Not at hA
    obtain ⟨t0, ht0⟩ := hA
    have hd : B t0 * B t0 = A t0 * A t0 := h t0 t0
    have hsq : B t0 = A t0 ∨ B t0 = -A t0 := mul_self_eq_mul_self_iff.mp hd
    rcases hsq with hs | hs
    · left
      funext x
      have hx := h x t0
      rw [hs] at hx
      exact mul_right_cancel₀ ht0 hx
    · right
      funext x
      have hx := h x t0
      rw [hs] at hx
      have : (-B x) * A t0 = A x * A t0 := by linarith
      have h2 := mul_right_cancel₀ ht0 this
      rw [Pi.neg_apply]
      linarith


/-- Remark 4.1: the anchored formula (4.6) and the rank-one criterion at an anchor `t0`. -/
theorem remark_4_1 (R : ℝ → ℝ → ℝ) (t0 : ℝ) (hq : 0 < R t0 t0) :
    ((∃ A : ℝ → ℝ, ∀ x y, R x y = A x * A y) ↔
      ∀ x y, R t0 t0 * R x y = R x t0 * R y t0) ∧
    ∀ A : ℝ → ℝ, (∀ x y, R x y = A x * A y) →
      (∀ x, A x = R x t0 / Real.sqrt (R t0 t0)) ∨ (∀ x, A x = -(R x t0 / Real.sqrt (R t0 t0))) := by
  have hs : Real.sqrt (R t0 t0) * Real.sqrt (R t0 t0) = R t0 t0 := Real.mul_self_sqrt hq.le
  have hs0 : Real.sqrt (R t0 t0) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, hA⟩ x y
    rw [hA t0 t0, hA x y, hA x t0, hA y t0]
    ring
  · intro h
    refine ⟨fun x => R x t0 / Real.sqrt (R t0 t0), fun x y => ?_⟩
    have hxy := h x y
    field_simp
    rw [Real.sq_sqrt hq.le]
    linarith
  · intro A hA
    have key : ∀ x y, (fun x => R x t0 / Real.sqrt (R t0 t0)) x *
        (fun x => R x t0 / Real.sqrt (R t0 t0)) y = A x * A y := by
      intro x y
      have e1 : R x t0 * R y t0 = R t0 t0 * (A x * A y) := by
        rw [hA x t0, hA y t0, hA t0 t0]
        ring
      simp only
      rw [div_mul_div_comm, hs, e1, mul_div_cancel_left₀ _ hq.ne']
    rcases theorem_4_1_unique A _ key with h | h
    · left
      intro x
      exact (congrFun h x).symm
    · right
      intro x
      have hx := congrFun h x
      simp only [Pi.neg_apply] at hx
      linarith

/-- Pointwise core of Lemma 4.1. -/
private lemma feas_pt (fz fw : ℝ) (h0 : 0 ≤ fz) (h1 : fz ≤ fw) (h2 : fw ≤ 1) :
    (fz ≤ ((fw + fz) / 2) ^ 2 ↔ 2 * Real.sqrt fz - fz ≤ fw) ∧
    (2 * Real.sqrt fz - fz ≤ fw ↔ Real.sqrt fz + Real.sqrt (1 - fw) ≤ 1) := by
  have hss : Real.sqrt fz * Real.sqrt fz = fz := Real.mul_self_sqrt h0
  have hs0 : 0 ≤ Real.sqrt fz := Real.sqrt_nonneg fz
  have hs1 : Real.sqrt fz ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hM : 0 ≤ (fw + fz) / 2 := by linarith
  constructor
  · constructor
    · intro h
      have : Real.sqrt fz ≤ (fw + fz) / 2 := (Real.sqrt_le_left hM).mpr h
      linarith
    · intro h
      have hle : Real.sqrt fz ≤ (fw + fz) / 2 := by linarith
      have := mul_self_le_mul_self hs0 hle
      nlinarith
  · have hiff : Real.sqrt (1 - fw) ≤ 1 - Real.sqrt fz ↔ 1 - fw ≤ (1 - Real.sqrt fz) ^ 2 :=
      Real.sqrt_le_left (by linarith)
    constructor
    · intro h
      have : Real.sqrt (1 - fw) ≤ 1 - Real.sqrt fz := hiff.mpr (by nlinarith)
      linarith
    · intro h
      have := hiff.mp (by linarith)
      nlinarith

/-- Lemma 4.1 (feasibility criterion). -/
theorem lemma_4_1 (FW FZ : ℝ → ℝ) (h47 : ∀ t, 0 ≤ FZ t ∧ FZ t ≤ FW t ∧ FW t ≤ 1) :
    (Feasible FW FZ ↔ ∀ t, Real.sqrt (FZ t) + Real.sqrt (1 - FW t) ≤ 1) ∧
    (Feasible FW FZ ↔ ∀ t, 2 * Real.sqrt (FZ t) - FZ t ≤ FW t) ∧
    (Feasible FW FZ → ∀ t, uPlus FW FZ t ∈ Set.Icc (0 : ℝ) 1 ∧ uMinus FW FZ t ∈ Set.Icc (0 : ℝ) 1) := by
  have P := fun t => feas_pt (FZ t) (FW t) (h47 t).1 (h47 t).2.1 (h47 t).2.2
  unfold Feasible midM
  refine ⟨forall_congr' fun t => (P t).1.trans (P t).2, forall_congr' fun t => (P t).1, ?_⟩
  intro hF t
  obtain ⟨h0, h1, h2⟩ := h47 t
  have hF' := hF t
  set M := (FW t + FZ t) / 2 with hMdef
  have hd0 : 0 ≤ M ^ 2 - FZ t := by linarith
  set a := Real.sqrt (M ^ 2 - FZ t) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haa : a * a = M ^ 2 - FZ t := Real.mul_self_sqrt hd0
  have hM0 : 0 ≤ M := by linarith
  have haM : a ≤ M := by nlinarith
  have hup : M + a ≤ 1 := by nlinarith
  simp only [uPlus, uMinus, midM, absA, ← hMdef, ← ha, Set.mem_Icc]
  refine ⟨⟨by linarith, hup⟩, ⟨by linarith, by linarith⟩⟩

/-- Lemma 4.2 (admissibility criterion). -/
theorem lemma_4_2 (FW FZ : ℝ → ℝ) (hF : Feasible FW FZ) :
    Admissible FW FZ ↔
      ∀ t₁ t₂, t₁ < t₂ → |absA FW FZ t₂ - absA FW FZ t₁| ≤ midM FW FZ t₂ - midM FW FZ t₁ := by
  unfold Admissible
  constructor
  · rintro ⟨-, hp, hm⟩ t₁ t₂ h
    have e1 := hp h.le
    have e2 := hm h.le
    simp only [uPlus, uMinus] at e1 e2
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · intro h
    refine ⟨hF, fun a b hab => ?_, fun a b hab => ?_⟩
    · rcases hab.lt_or_eq with hlt | heq
      · have := abs_sub_le_iff.mp (h a b hlt)
        simp only [uPlus]
        linarith [this.2]
      · rw [heq]
    · rcases hab.lt_or_eq with hlt | heq
      · have := abs_sub_le_iff.mp (h a b hlt)
        simp only [uMinus]
        linarith [this.1]
      · rw [heq]

/-- Section 5.3 example: four pairs `(0, 0)` and four pairs `(1, 1)`. With `n = 8`, `s_B = 8`,
`z_B = 4`, the inclusive upper hypergeometric tail is `1/70` at `k = 4` and `0` otherwise, and
`1/70 < 0.05/2`. -/
theorem example_5_3 :
    (∀ k ∈ Finset.range 9,
      (∑ z ∈ Finset.Icc 4 (8 - k), (Nat.choose k z * Nat.choose (8 - k) (8 - k - z) : ℚ)) /
          Nat.choose 8 (8 - k) = if k = 4 then 1 / 70 else 0) ∧
    (1 / 70 : ℚ) < 5 / 100 / 2 := by
  refine ⟨?_, by norm_num⟩
  intro k hk
  simp only [Finset.mem_range] at hk
  interval_cases k <;> simp [Finset.sum_Icc_succ_top, Nat.choose]

/-- Corollary 6.3, the identity behind (6.6): `∑_{j=r}^{n} C(j-1, r-1) = C(n, r)`. -/
theorem coro_6_3_hockey (n r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc r n, Nat.choose (j - 1) (r - 1) = Nat.choose n r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n k with h | h
    · have h1 : Finset.Icc (k + 1) (n + 1) ⊆ {n + 1} := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_singleton]
        omega
      rcases Nat.lt_or_ge (n + 1) (k + 1) with h2 | h2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt h2]
      · have : n + 1 = k + 1 := by omega
        rw [this, Finset.Icc_self, Finset.sum_singleton]
        simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ' n k]
      simp only [Nat.add_sub_cancel]
      ring


/-- Proposition 5.1, (5.5): from `‖M̂ - M‖ ≤ ε` and `‖Ĥs - Hs‖ ≤ ε` with values in `[0, 1]`,
`|R̂ - R| ≤ 3ε` pointwise. -/
theorem prop_5_1_R (a b c d h h' ε : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hac : |a - c| ≤ ε) (hbd : |b - d| ≤ ε) (hh : |h' - h| ≤ ε) :
    |a * b - c * d| ≤ 2 * ε ∧ |(a * b - h') - (c * d - h)| ≤ 3 * ε := by
  obtain ⟨_, _⟩ := hb
  obtain ⟨_, _⟩ := hc
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hd0, hd1⟩ := hd
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  have t1 : |a * (b - d)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg ha0]
    calc a * |b - d| ≤ 1 * |b - d| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact hbd
  have t2 : |d * (a - c)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hd0]
    calc d * |a - c| ≤ 1 * |a - c| := mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact hac
  have k1 : |a * b - c * d| ≤ 2 * ε := by
    rw [e]
    linarith [abs_add_le (a * (b - d)) (d * (a - c))]
  refine ⟨k1, ?_⟩
  have e2 : (a * b - h') - (c * d - h) = (a * b - c * d) + -(h' - h) := by ring
  rw [e2]
  have := abs_add_le (a * b - c * d) (-(h' - h))
  rw [abs_neg] at this
  linarith

/-- Proposition 5.2: the discriminant `D(u, v) = (u + v)^2 - 4v` is `4`-Lipschitz in the
sup-norm on `[0, 1]^2`. -/
theorem prop_5_2_disc (u v u' v' ε : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (hv' : v' ∈ Set.Icc (0 : ℝ) 1)
    (h1 : |u - u'| ≤ ε) (h2 : |v - v'| ≤ ε) :
    |disc u v - disc u' v'| ≤ 4 * ε := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  obtain ⟨hu0', hu1'⟩ := hu'
  obtain ⟨hv0', hv1'⟩ := hv'
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have key : disc u v - disc u' v' =
      (u + v + u' + v') * (u - u') + (u + v + u' + v' - 4) * (v - v') := by
    unfold disc; ring
  set S := u + v + u' + v' with hS
  have hS0 : 0 ≤ S := by linarith
  have hS4 : 0 ≤ 4 - S := by linarith
  have p1 : S * (u - u') ≤ S * ε := mul_le_mul_of_nonneg_left h1b hS0
  have p2 : S * (-ε) ≤ S * (u - u') := mul_le_mul_of_nonneg_left h1a hS0
  have p3 : (4 - S) * (-(v - v')) ≤ (4 - S) * ε := mul_le_mul_of_nonneg_left (by linarith) hS4
  have p4 : (4 - S) * (-ε) ≤ (4 - S) * (-(v - v')) :=
    mul_le_mul_of_nonneg_left (by linarith) hS4
  rw [key, abs_le]
  constructor <;> nlinarith

/-- `(√a - √b)^2 ≤ |a - b|` for nonnegative `a`, `b`. -/
private lemma sqrt_sub_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have sa := Real.sq_sqrt ha
  have sb := Real.sq_sqrt hb
  have p := Real.sqrt_nonneg a
  have q := Real.sqrt_nonneg b
  rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h
  · have : a ≤ b := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · have : b ≤ a := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- Proposition 5.2, global magnitude bound: `|Â^mag - |A|| ≤ sqrt ε`. -/
theorem prop_5_2_global (D Dh ε : ℝ) (hD : 0 ≤ D) (h : |Dh - D| ≤ 4 * ε) :
    |Real.sqrt (max Dh 0) / 2 - Real.sqrt D / 2| ≤ Real.sqrt ε := by
  have hε : 0 ≤ ε := by linarith [abs_nonneg (Dh - D)]
  have hm : |max Dh 0 - D| ≤ 4 * ε := by
    rcases le_total 0 Dh with h0 | h0
    · rw [max_eq_left h0]; exact h
    · rw [max_eq_right h0, zero_sub, abs_neg, abs_of_nonneg hD]
      have := (abs_le.mp h).1
      linarith
  have hs := sqrt_sub_sq_le (max Dh 0) D (le_max_right _ _) hD
  apply Real.abs_le_sqrt
  have e : (Real.sqrt (max Dh 0) / 2 - Real.sqrt D / 2) ^ 2 =
      (Real.sqrt (max Dh 0) - Real.sqrt D) ^ 2 / 4 := by ring
  rw [e]
  linarith

/-- Proposition 5.2, local recovery (5.9) on a region where `|A| ≥ η > 0`. -/
theorem prop_5_2_local (D Dh ε η : ℝ) (hη : 0 < η) (hD : 4 * η ^ 2 ≤ D) (h : |Dh - D| ≤ 4 * ε)
    (hε : ε < η ^ 2) :
    |Real.sqrt (max Dh 0) / 2 - Real.sqrt D / 2| ≤ ε / (η + Real.sqrt (η ^ 2 - ε)) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hw0 : 0 ≤ η ^ 2 - ε := by linarith
  set w := Real.sqrt (η ^ 2 - ε) with hw
  have hww : w ^ 2 = η ^ 2 - ε := Real.sq_sqrt hw0
  have hwnn : 0 ≤ w := Real.sqrt_nonneg _
  have hDh : 4 * w ^ 2 ≤ Dh := by rw [hww]; linarith
  have hDh0 : 0 ≤ Dh := by nlinarith
  rw [max_eq_left hDh0]
  set x := Real.sqrt Dh with hx
  set y := Real.sqrt D with hy
  have hxx : x ^ 2 = Dh := Real.sq_sqrt hDh0
  have hyy : y ^ 2 = D := Real.sq_sqrt (by nlinarith)
  have hx2 : 2 * w ≤ x := (Real.le_sqrt (by linarith) hDh0).mpr (by nlinarith)
  have hy2 : 2 * η ≤ y := (Real.le_sqrt (by linarith) (by nlinarith)).mpr (by nlinarith)
  have hpos : 0 < η + w := by linarith
  rw [le_div_iff₀ hpos]
  have hprod : |x / 2 - y / 2| * (x + y) = |Dh - D| / 2 := by
    have e : (x / 2 - y / 2) * (x + y) = (Dh - D) / 2 := by rw [← hxx, ← hyy]; ring
    rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + y), ← abs_mul, e, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hab := abs_nonneg (x / 2 - y / 2)
  have : |x / 2 - y / 2| * (2 * (η + w)) ≤ |x / 2 - y / 2| * (x + y) :=
    mul_le_mul_of_nonneg_left (by linarith) hab
  nlinarith

/-- Proposition 5.3, (5.11): the anchored reconstruction error bound at one threshold. -/
theorem prop_5_3_bound (q qh r ε R Rh a : ℝ) (hr : 0 < r) (hq : r ≤ q) (hqh : |qh - q| ≤ ε)
    (hε : ε < r / 2) (hR : R = a * Real.sqrt q) (ha : |a| ≤ 1 / 2) (hRh : |Rh - R| ≤ 3 * ε) :
    r / 2 ≤ qh ∧
      |Rh / Real.sqrt qh - a| ≤ (3 * Real.sqrt (2 / r) + 1 / ((1 + Real.sqrt 2) * r)) * ε := by
  obtain ⟨hl, hu⟩ := abs_le.mp hqh
  have hε0 : 0 ≤ ε := by linarith [abs_nonneg (qh - q)]
  have hqh2 : r / 2 ≤ qh := by linarith
  refine ⟨hqh2, ?_⟩
  -- notation
  have hr2 : 0 < r / 2 := by linarith
  set c := Real.sqrt (r / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr hr2
  have hcc : c * c = r / 2 := Real.mul_self_sqrt hr2.le
  have hsr : Real.sqrt r = Real.sqrt 2 * c := by
    rw [hc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have h2r : Real.sqrt (2 / r) = 1 / c := by
    rw [hc, one_div, ← Real.sqrt_inv]
    congr 1; field_simp
  set sh := Real.sqrt qh with hsh
  set sq := Real.sqrt q with hsq
  have hshc : c ≤ sh := Real.sqrt_le_sqrt hqh2
  have hsqr : Real.sqrt r ≤ sq := Real.sqrt_le_sqrt hq
  have hsh0 : 0 < sh := lt_of_lt_of_le hc0 hshc
  have hss : sh * sh = qh := Real.mul_self_sqrt (by linarith)
  have hqq : sq * sq = q := Real.mul_self_sqrt (by linarith)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  -- decomposition
  have dec : Rh / sh - a = (Rh - R) / sh + a * (sq - sh) / sh := by
    rw [hR]; field_simp; ring
  -- |sq - sh| (sq + sh) ≤ ε
  have hdiff : |sq - sh| * (sq + sh) ≤ ε := by
    have e : (sq - sh) * (sq + sh) = q - qh := by rw [← hqq, ← hss]; ring
    rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ sq + sh), ← abs_mul, e, abs_sub_comm]
    exact hqh
  have hsum : Real.sqrt r + c ≤ sq + sh := by linarith
  have hrc : 0 < Real.sqrt r + c := by nlinarith
  have hd2 : |sq - sh| ≤ ε / (Real.sqrt r + c) := by
    rw [le_div_iff₀ hrc]
    calc |sq - sh| * (Real.sqrt r + c) ≤ |sq - sh| * (sq + sh) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ ≤ ε := hdiff
  have T1 : |(Rh - R) / sh| ≤ 3 * ε / c := by
    rw [abs_div, abs_of_pos hsh0]
    calc |Rh - R| / sh ≤ 3 * ε / sh := div_le_div_of_nonneg_right hRh hsh0.le
      _ ≤ 3 * ε / c := div_le_div_of_nonneg_left (by linarith) hc0 hshc
  have T2 : |a * (sq - sh) / sh| ≤ (1 / 2) * (ε / (Real.sqrt r + c)) / c := by
    rw [abs_div, abs_mul, abs_of_pos hsh0]
    calc |a| * |sq - sh| / sh ≤ (1 / 2) * (ε / (Real.sqrt r + c)) / sh := by
          apply div_le_div_of_nonneg_right _ hsh0.le
          exact mul_le_mul ha hd2 (abs_nonneg _) (by norm_num)
      _ ≤ (1 / 2) * (ε / (Real.sqrt r + c)) / c :=
          div_le_div_of_nonneg_left (by positivity) hc0 hshc
  have hfin : 3 * ε / c + (1 / 2) * (ε / (Real.sqrt r + c)) / c =
      (3 * Real.sqrt (2 / r) + 1 / ((1 + Real.sqrt 2) * r)) * ε := by
    rw [h2r]
    have hr' : r = 2 * (c * c) := by linarith
    rw [hsr] at hrc ⊢
    rw [hr']
    field_simp
    ring
  rw [dec, ← hfin]
  calc |(Rh - R) / sh + a * (sq - sh) / sh| ≤ |(Rh - R) / sh| + |a * (sq - sh) / sh| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add T1 T2

/-- Example 4.1: the logit of a log-logistic cdf is affine in `x = log t`. -/
theorem example_4_1 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    Real.log (logLogistic α β (Real.exp x) / (1 - logLogistic α β (Real.exp x))) =
      β * x - β * Real.log α := by
  have _hβ0 : 0 < β := hβ
  have hb : 0 < α / Real.exp x := div_pos hα (Real.exp_pos x)
  have hp : 0 < (α / Real.exp x) ^ β := Real.rpow_pos_of_pos hb β
  have e : logLogistic α β (Real.exp x) / (1 - logLogistic α β (Real.exp x)) =
      ((α / Real.exp x) ^ β)⁻¹ := by
    unfold logLogistic
    set p := (α / Real.exp x) ^ β with hpdef
    have h1 : (1 : ℝ) + p ≠ 0 := by linarith
    have h2 : p ≠ 0 := hp.ne'
    field_simp
    rw [add_sub_cancel_left, div_self h2]
  rw [e, Real.log_inv, Real.log_rpow hb, Real.log_div hα.ne' (Real.exp_pos x).ne', Real.log_exp]
  ring


private lemma ms_min (w : ℝ) : MeasurableSet {p : ℝ × ℝ | min p.1 p.2 ≤ w} :=
  measurableSet_le (measurable_fst.min measurable_snd) measurable_const

private lemma ms_max (w : ℝ) : MeasurableSet {p : ℝ × ℝ | max p.1 p.2 ≤ w} :=
  measurableSet_le (measurable_fst.max measurable_snd) measurable_const

private lemma ms_fst (w : ℝ) : MeasurableSet {p : ℝ × ℝ | p.1 ≤ w} :=
  measurableSet_le measurable_fst measurable_const

private lemma ms_snd (w : ℝ) : MeasurableSet {p : ℝ × ℝ | p.2 ≤ w} :=
  measurableSet_le measurable_snd measurable_const

/-- (2.1) and (2.2): the min-max cdf `K` in terms of the latent joint cdf `H`. -/
theorem eqn_2_1_2_2 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    (∀ w z : ℝ, z < w → minMaxCdf μ w z = minMaxCdf μ z z) ∧
    (∀ w z : ℝ, w ≤ z →
      minMaxCdf μ w z = jointCdf μ w z + jointCdf μ z w - jointCdf μ w w) := by
  refine ⟨fun w z hzw => ?_, fun w z hwz => ?_⟩
  · unfold minMaxCdf
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h2⟩
      exact ⟨(min_le_max).trans h2, h2⟩
    · rintro ⟨-, h2⟩
      exact ⟨((min_le_max).trans h2).trans hzw.le, h2⟩
  · have hU : {p : ℝ × ℝ | min p.1 p.2 ≤ w ∧ max p.1 p.2 ≤ z} =
        (Set.Iic w ×ˢ Set.Iic z) ∪ (Set.Iic z ×ˢ Set.Iic w) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Iic, min_le_iff,
        max_le_iff]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h1, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, h1.trans hwz, h2⟩
        · exact ⟨Or.inr h2, h1, h2.trans hwz⟩
    have hI : (Set.Iic w ×ˢ Set.Iic z) ∩ (Set.Iic z ×ˢ Set.Iic w) =
        Set.Iic w ×ˢ Set.Iic w := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h1, -⟩, -, h4⟩
        exact ⟨h1, h4⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans hwz⟩, h1.trans hwz, h2⟩
    have key := measureReal_union_add_inter (μ := μ) (s := Set.Iic w ×ˢ Set.Iic z)
      (t := Set.Iic z ×ˢ Set.Iic w) (measurableSet_Iic.prod measurableSet_Iic)
    rw [hI] at key
    unfold minMaxCdf jointCdf
    rw [hU]
    linarith

/-- (2.3): `FZ(t) = H(t, t)` and `FX + FY = FW + FZ`. -/
theorem eqn_2_3 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (t : ℝ) :
    cdfMax μ t = jointCdf μ t t ∧ cdfX μ t + cdfY μ t = cdfMin μ t + cdfMax μ t := by
  constructor
  · unfold cdfMax jointCdf
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, max_le_iff]
  · have hU : {p : ℝ × ℝ | p.1 ≤ t} ∪ {p : ℝ × ℝ | p.2 ≤ t} = {p : ℝ × ℝ | min p.1 p.2 ≤ t} := by
      ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq, min_le_iff]
    have hI : {p : ℝ × ℝ | p.1 ≤ t} ∩ {p : ℝ × ℝ | p.2 ≤ t} = {p : ℝ × ℝ | max p.1 p.2 ≤ t} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, max_le_iff]
    have key := measureReal_union_add_inter (μ := μ) (s := {p : ℝ × ℝ | p.1 ≤ t}) (ms_snd t)
    rw [hU, hI] at key
    unfold cdfX cdfY cdfMin cdfMax
    linarith

/-- (2.9) second part and (2.10). -/
theorem eqn_2_9_2_10 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real {p : ℝ × ℝ | t < p.1 ∧ t < p.2} = 1 - cdfMin μ t ∧
    μ.real {p : ℝ × ℝ | min p.1 p.2 ≤ t ∧ t < max p.1 p.2} = cdfMin μ t - cdfMax μ t := by
  constructor
  · have hc : {p : ℝ × ℝ | t < p.1 ∧ t < p.2} = {p : ℝ × ℝ | min p.1 p.2 ≤ t}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, lt_min_iff]
    rw [hc, measureReal_compl (ms_min t), probReal_univ]
    rfl
  · have hd : {p : ℝ × ℝ | min p.1 p.2 ≤ t ∧ t < max p.1 p.2} =
        {p : ℝ × ℝ | min p.1 p.2 ≤ t} \ {p : ℝ × ℝ | max p.1 p.2 ≤ t} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
    have hsub : {p : ℝ × ℝ | max p.1 p.2 ≤ t} ⊆ {p : ℝ × ℝ | min p.1 p.2 ≤ t} :=
      fun p (hp : max p.1 p.2 ≤ t) => (show min p.1 p.2 ≤ t from min_le_max.trans hp)
    rw [hd, measureReal_sdiff hsub (ms_max t)]
    rfl

/-- (3.8) and (3.9): every compatible latent marginal lies between `FZ` and `FW`. -/
theorem eqn_3_8_3_9 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (t : ℝ) :
    cdfMax μ t ≤ cdfX μ t ∧ cdfX μ t ≤ cdfMin μ t ∧
    cdfMax μ t ≤ cdfY μ t ∧ cdfY μ t ≤ cdfMin μ t ∧
    |cdfX μ t - midM (cdfMin μ) (cdfMax μ) t| = |cdfY μ t - midM (cdfMin μ) (cdfMax μ) t| ∧
    |cdfX μ t - midM (cdfMin μ) (cdfMax μ) t| ≤ (cdfMin μ t - cdfMax μ t) / 2 := by
  have a1 : cdfMax μ t ≤ cdfX μ t :=
    measureReal_mono (fun p (hp : max p.1 p.2 ≤ t) => (le_max_left _ _).trans hp)
  have a2 : cdfX μ t ≤ cdfMin μ t :=
    measureReal_mono (fun p (hp : p.1 ≤ t) => (min_le_left _ _).trans hp)
  have a3 : cdfMax μ t ≤ cdfY μ t :=
    measureReal_mono (fun p (hp : max p.1 p.2 ≤ t) => (le_max_right _ _).trans hp)
  have a4 : cdfY μ t ≤ cdfMin μ t :=
    measureReal_mono (fun p (hp : p.2 ≤ t) => (min_le_right _ _).trans hp)
  have hs := (eqn_2_3 μ t).2
  refine ⟨a1, a2, a3, a4, ?_, ?_⟩
  · have e : cdfY μ t - midM (cdfMin μ) (cdfMax μ) t =
        -(cdfX μ t - midM (cdfMin μ) (cdfMax μ) t) := by
      unfold midM; linarith
    rw [e, abs_neg]
  · unfold midM
    rw [abs_le]
    constructor <;> linarith

/-- Sharpness of (3.8): assigning the smaller value to `X` (the rule `ρ ≡ 1`) keeps the
min-max law and gives `FX = FW`, `FY = FZ`. -/
theorem sharp_3_8 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    let ν := μ.map (fun p : ℝ × ℝ => (min p.1 p.2, max p.1 p.2))
    minMaxCdf ν = minMaxCdf μ ∧ cdfX ν = cdfMin μ ∧ cdfY ν = cdfMax μ := by
  intro ν
  simp only [ν]
  have hf : Measurable (fun p : ℝ × ℝ => (min p.1 p.2, max p.1 p.2)) :=
    (measurable_fst.min measurable_snd).prodMk (measurable_fst.max measurable_snd)
  refine ⟨?_, ?_, ?_⟩
  · funext w z
    unfold minMaxCdf
    rw [map_measureReal_apply hf (s := {p : ℝ × ℝ | min p.1 p.2 ≤ w ∧ max p.1 p.2 ≤ z})
      ((ms_min w).inter (ms_max z))]
    congr 1
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [min_eq_left min_le_max, max_eq_right min_le_max]
  · funext t
    unfold cdfX cdfMin
    rw [map_measureReal_apply hf (ms_fst t)]
    rfl
  · funext t
    unfold cdfY cdfMax
    rw [map_measureReal_apply hf (ms_snd t)]
    rfl

/-- Joint cdf of a product law. -/
private lemma joint_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x y : ℝ) : jointCdf (μ.prod ν) x y = cdfOf μ x * cdfOf ν y := by
  unfold jointCdf cdfOf
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def, measureReal_def]

/-- (4.1): under independence `FZ = FX FY` and `FW = FX + FY - FX FY`. -/
theorem eqn_4_1 (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepExtrema (cdfOf μ) (cdfOf ν) (cdfMin (μ.prod ν)) (cdfMax (μ.prod ν)) := by
  intro t
  have hZ : cdfMax (μ.prod ν) t = cdfOf μ t * cdfOf ν t := by
    rw [(eqn_2_3 (μ.prod ν) t).1, joint_prod]
  have hX : cdfX (μ.prod ν) t = cdfOf μ t := by
    unfold cdfX cdfOf
    have : {p : ℝ × ℝ | p.1 ≤ t} = Set.Iic t ×ˢ Set.univ := by ext p; simp
    rw [this, measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
  have hY : cdfY (μ.prod ν) t = cdfOf ν t := by
    unfold cdfY cdfOf
    have : {p : ℝ × ℝ | p.2 ≤ t} = Set.univ ×ˢ Set.Iic t := by ext p; simp
    rw [this, measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  have hs := (eqn_2_3 (μ.prod ν) t).2
  refine ⟨?_, hZ⟩
  rw [hX, hY, hZ] at hs
  linarith

/-- Theorem 4.1, (i) ⇒ (ii): for a product law, `R(x, y) = M(x) M(y) - Hs(x, y)` factors as
`A(x) A(y)` with `A = (FX - FY) / 2`, where `Hs` is the symmetrized cdf. -/
theorem theorem_4_1_forward (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x y : ℝ) :
    midM (cdfMin (μ.prod ν)) (cdfMax (μ.prod ν)) x * midM (cdfMin (μ.prod ν)) (cdfMax (μ.prod ν)) y -
        (jointCdf (μ.prod ν) x y + jointCdf (μ.prod ν) y x) / 2 =
      ((cdfOf μ x - cdfOf ν x) / 2) * ((cdfOf μ y - cdfOf ν y) / 2) := by
  obtain ⟨hWx, hZx⟩ := eqn_4_1 μ ν x
  obtain ⟨hWy, hZy⟩ := eqn_4_1 μ ν y
  rw [joint_prod, joint_prod]
  unfold midM
  rw [hWx, hZx, hWy, hZy]
  ring


/-- If `M` is a cdf and `|B t - B s| ≤ M t - M s` for `s < t`, with `B → 0` at both tails,
then `M + B` and `M - B` are cdfs. -/
private lemma cdf_pm (M B : ℝ → ℝ) (hM : IsCDF M)
    (hinc : ∀ s t, s < t → |B t - B s| ≤ M t - M s)
    (hB0 : Tendsto B atBot (𝓝 0)) (hB1 : Tendsto B atTop (𝓝 0)) :
    IsCDF (fun t => M t + B t) ∧ IsCDF (fun t => M t - B t) := by
  obtain ⟨hmono, hrc, hbot, htop⟩ := hM
  have hle : ∀ s t, s ≤ t → |B t - B s| ≤ M t - M s := by
    intro s t hst
    rcases hst.lt_or_eq with h | h
    · exact hinc s t h
    · rw [h]; simp
  have hBrc : ∀ x, ContinuousWithinAt B (Set.Ici x) x := by
    intro x
    have hMx : Tendsto (fun y => M y - M x) (𝓝[Set.Ici x] x) (𝓝 0) := by
      have := ((hrc x).tendsto).sub_const (M x)
      simpa using this
    unfold ContinuousWithinAt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hMx
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs]
    exact hle x y hy
  refine ⟨⟨fun s t hst => ?_, fun x => (hrc x).add (hBrc x), ?_, ?_⟩,
    ⟨fun s t hst => ?_, fun x => (hrc x).sub (hBrc x), ?_, ?_⟩⟩
  · have := (abs_le.mp (hle s t hst)).1
    linarith
  · simpa using hbot.add hB0
  · simpa using htop.add hB1
  · have := (abs_le.mp (hle s t hst)).2
    linarith
  · simpa using hbot.sub hB0
  · simpa using htop.sub hB1

/-- The midpoint of two cdfs is a cdf. -/
private lemma midM_cdf (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ) : IsCDF (midM FW FZ) := by
  obtain ⟨m1, r1, b1, t1⟩ := hW
  obtain ⟨m2, r2, b2, t2⟩ := hZ
  refine ⟨fun s t hst => ?_, fun x => ?_, ?_, ?_⟩
  · unfold midM; linarith [m1 hst, m2 hst]
  · exact ((r1 x).add (r2 x)).div_const 2
  · have := (b1.add b2).div_const 2
    rw [add_zero, zero_div] at this
    exact this
  · have := (t1.add t2).div_const 2
    norm_num at this
    exact this

/-- `M^2 - FZ → 0` at both tails. -/
private lemma disc_tails (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ) :
    Tendsto (fun t => midM FW FZ t ^ 2 - FZ t) atBot (𝓝 0) ∧
    Tendsto (fun t => midM FW FZ t ^ 2 - FZ t) atTop (𝓝 0) := by
  obtain ⟨-, -, hb, ht⟩ := midM_cdf FW FZ hW hZ
  constructor
  · simpa using (hb.pow 2).sub hZ.2.2.1
  · simpa using (ht.pow 2).sub hZ.2.2.2

/-- `|A| → 0` at both tails. -/
private lemma absA_tails (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ) :
    Tendsto (absA FW FZ) atBot (𝓝 0) ∧ Tendsto (absA FW FZ) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := disc_tails FW FZ hW hZ
  constructor
  · have := h1.sqrt
    rw [Real.sqrt_zero] at this
    exact this
  · have := h2.sqrt
    rw [Real.sqrt_zero] at this
    exact this

private lemma absA_sq (FW FZ : ℝ → ℝ) (hF : Feasible FW FZ) (t : ℝ) :
    absA FW FZ t ^ 2 = midM FW FZ t ^ 2 - FZ t :=
  Real.sq_sqrt (by linarith [hF t])

/-- Algebra of (4.1) for `M ± B` with `B^2 = M^2 - FZ`. -/
private lemma indep_of_sq (FW FZ B : ℝ → ℝ) (hB : ∀ t, B t ^ 2 = midM FW FZ t ^ 2 - FZ t) :
    IndepExtrema (fun t => midM FW FZ t + B t) (fun t => midM FW FZ t - B t) FW FZ := by
  intro t
  have h := hB t
  unfold midM at h ⊢
  constructor <;> nlinarith [h]

/-- Theorem 4.1, (ii) ⇒ (i), cdf part: if `A(t)^2 = M(t)^2 - FZ(t)` and the symmetrized law gives
nonnegative mass `[M(t) - M(s)]^2 - [A(t) - A(s)]^2` to every square `(s, t]^2`, then `M + A` and
`M - A` are automatically cdfs. -/
theorem theorem_4_1_cdfs (FW FZ A : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ)
    (hA : ∀ t, A t ^ 2 = midM FW FZ t ^ 2 - FZ t)
    (hsq : ∀ s t, s < t → 0 ≤ (midM FW FZ t - midM FW FZ s) ^ 2 - (A t - A s) ^ 2) :
    IsCDF (fun t => midM FW FZ t + A t) ∧ IsCDF (fun t => midM FW FZ t - A t) := by
  have hM := midM_cdf FW FZ hW hZ
  have hinc : ∀ s t, s < t → |A t - A s| ≤ midM FW FZ t - midM FW FZ s := by
    intro s t hst
    have h1 : (A t - A s) ^ 2 ≤ (midM FW FZ t - midM FW FZ s) ^ 2 := by linarith [hsq s t hst]
    have h2 := sq_le_sq.mp h1
    exact h2.trans (le_of_eq (abs_of_nonneg (by linarith [hM.1 hst.le])))
  obtain ⟨d0, d1⟩ := disc_tails FW FZ hW hZ
  have habs : ∀ t, |A t| = Real.sqrt (midM FW FZ t ^ 2 - FZ t) := by
    intro t; rw [← hA t, Real.sqrt_sq_eq_abs]
  have hA0 : Tendsto A atBot (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have : (abs ∘ A) = fun t => Real.sqrt (midM FW FZ t ^ 2 - FZ t) := funext habs
    rw [this]; simpa using d0.sqrt
  have hA1 : Tendsto A atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have : (abs ∘ A) = fun t => Real.sqrt (midM FW FZ t ^ 2 - FZ t) := funext habs
    rw [this]; simpa using d1.sqrt
  exact cdf_pm (midM FW FZ) A hM hinc hA0 hA1

/-- Theorem 4.3, converse part: every sign selector satisfying (4.14) gives cdfs (4.15)
satisfying (4.1). -/
theorem theorem_4_3_cdfs_arch (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ)
    (hadm : Admissible FW FZ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = 1 ∨ σ t = -1)
    (hinc : ∀ s t, s < t → |branch FW FZ σ t - branch FW FZ σ s| ≤ midM FW FZ t - midM FW FZ s) :
    IsCDF (fun t => midM FW FZ t + branch FW FZ σ t) ∧
      IsCDF (fun t => midM FW FZ t - branch FW FZ σ t) ∧
      IndepExtrema (fun t => midM FW FZ t + branch FW FZ σ t)
        (fun t => midM FW FZ t - branch FW FZ σ t) FW FZ := by
  have hM := midM_cdf FW FZ hW hZ
  obtain ⟨a0, a1⟩ := absA_tails FW FZ hW hZ
  have habs : ∀ t, |branch FW FZ σ t| = absA FW FZ t := by
    intro t
    unfold branch
    rcases hσ t with h | h <;>
      · rw [h, abs_mul]
        simp [abs_of_nonneg (Real.sqrt_nonneg _), absA]
  have hB0 : Tendsto (branch FW FZ σ) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have : (abs ∘ branch FW FZ σ) = absA FW FZ := funext habs
    rw [this]; exact a0
  have hB1 : Tendsto (branch FW FZ σ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have : (abs ∘ branch FW FZ σ) = absA FW FZ := funext habs
    rw [this]; exact a1
  obtain ⟨c1, c2⟩ := cdf_pm (midM FW FZ) (branch FW FZ σ) hM hinc hB0 hB1
  refine ⟨c1, c2, indep_of_sq FW FZ (branch FW FZ σ) fun t => ?_⟩
  rw [← sq_abs, habs t, absA_sq FW FZ hadm.1 t]

/-- Theorem 4.2, (ii) ⇒ (i) at the level of cdfs: the roots are cdfs reproducing `FW`, `FZ`. -/
theorem theorem_4_2_sufficient (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ)
    (h47 : ∀ t, FZ t ≤ FW t) (hadm : Admissible FW FZ) :
    IsCDF (uPlus FW FZ) ∧ IsCDF (uMinus FW FZ) ∧
      IndepExtrema (uPlus FW FZ) (uMinus FW FZ) FW FZ := by
  have _h47' := h47
  have hinc := (lemma_4_2 FW FZ hadm.1).mp hadm
  have hb : ∀ t, branch FW FZ (fun _ => 1) t = absA FW FZ t := fun t => by simp [branch]
  have hinc' : ∀ s t, s < t → |branch FW FZ (fun _ => 1) t - branch FW FZ (fun _ => 1) s| ≤
      midM FW FZ t - midM FW FZ s := by
    intro s t hst; rw [hb, hb]; exact hinc s t hst
  obtain ⟨c1, c2, c3⟩ := theorem_4_3_cdfs_arch FW FZ hW hZ hadm (fun _ => 1) (fun _ => Or.inl rfl) hinc'
  have e1 : uPlus FW FZ = fun t => midM FW FZ t + branch FW FZ (fun _ => 1) t := by
    funext t; rw [hb]; rfl
  have e2 : uMinus FW FZ = fun t => midM FW FZ t - branch FW FZ (fun _ => 1) t := by
    funext t; rw [hb]; rfl
  rw [e1, e2]
  exact ⟨c1, c2, c3⟩

/-- Under (4.1), `M = (FX + FY)/2` and `|A| = |FX - FY|/2`. -/
private lemma mid_abs_of_indep (FX FY FW FZ : ℝ → ℝ) (h : IndepExtrema FX FY FW FZ) (t : ℝ) :
    midM FW FZ t = (FX t + FY t) / 2 ∧ absA FW FZ t = |FX t - FY t| / 2 := by
  obtain ⟨hw, hz⟩ := h t
  have hm : midM FW FZ t = (FX t + FY t) / 2 := by unfold midM; rw [hw, hz]; ring
  refine ⟨hm, ?_⟩
  unfold absA
  rw [hm, hz]
  have e : ((FX t + FY t) / 2) ^ 2 - FX t * FY t = ((FX t - FY t) / 2) ^ 2 := by ring
  rw [e, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Theorem 4.2, (i) ⇒ (ii) at the level of cdfs, with the root identification and the
stochastically ordered selection (4.12). -/
theorem theorem_4_2_necessary (FX FY FW FZ : ℝ → ℝ) (hX : IsCDF FX) (hY : IsCDF FY)
    (h : IndepExtrema FX FY FW FZ) :
    Admissible FW FZ ∧
    (∀ t, (FX t = uPlus FW FZ t ∧ FY t = uMinus FW FZ t) ∨
      (FX t = uMinus FW FZ t ∧ FY t = uPlus FW FZ t)) ∧
    ((∀ t, FY t ≤ FX t) → FX = uPlus FW FZ ∧ FY = uMinus FW FZ) := by
  have hP : ∀ t, uPlus FW FZ t = max (FX t) (FY t) := by
    intro t
    obtain ⟨hm, ha⟩ := mid_abs_of_indep FX FY FW FZ h t
    unfold uPlus; rw [hm, ha]
    rcases le_total (FX t) (FY t) with c | c
    · rw [max_eq_right c, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left c, abs_of_nonneg (by linarith)]; ring
  have hMn : ∀ t, uMinus FW FZ t = min (FX t) (FY t) := by
    intro t
    obtain ⟨hm, ha⟩ := mid_abs_of_indep FX FY FW FZ h t
    unfold uMinus; rw [hm, ha]
    rcases le_total (FX t) (FY t) with c | c
    · rw [min_eq_left c, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right c, abs_of_nonneg (by linarith)]; ring
  have hfeas : Feasible FW FZ := by
    intro t
    obtain ⟨hw, hz⟩ := h t
    unfold midM; rw [hw, hz]
    nlinarith [sq_nonneg (FX t - FY t)]
  refine ⟨⟨hfeas, ?_, ?_⟩, ?_, ?_⟩
  · have : uPlus FW FZ = fun t => max (FX t) (FY t) := funext hP
    rw [this]; exact hX.1.max hY.1
  · have : uMinus FW FZ = fun t => min (FX t) (FY t) := funext hMn
    rw [this]; exact hX.1.min hY.1
  · intro t
    rw [hP t, hMn t]
    rcases le_total (FX t) (FY t) with c | c
    · right; exact ⟨(min_eq_left c).symm, (max_eq_right c).symm⟩
    · left; exact ⟨(max_eq_left c).symm, (min_eq_right c).symm⟩
  · intro hord
    constructor
    · funext t; rw [hP t, max_eq_left (hord t)]
    · funext t; rw [hMn t, min_eq_right (hord t)]

/-- Theorem 4.3 (global branch characterization). -/
theorem theorem_4_3 (FW FZ FX FY : ℝ → ℝ) (hadm : Admissible FW FZ) (hX : IsCDF FX)
    (hY : IsCDF FY) :
    IndepExtrema FX FY FW FZ ↔
      ∃ σ : ℝ → ℝ, (∀ t, σ t = 1 ∨ σ t = -1) ∧
        (∀ s t, s < t → |branch FW FZ σ t - branch FW FZ σ s| ≤ midM FW FZ t - midM FW FZ s) ∧
        ∀ t, FX t = midM FW FZ t + branch FW FZ σ t ∧ FY t = midM FW FZ t - branch FW FZ σ t := by
  constructor
  · intro h
    refine ⟨fun t => if FY t ≤ FX t then 1 else -1, fun t => by dsimp only; split_ifs <;> simp, ?_⟩
    have hB : ∀ t, branch FW FZ (fun t => if FY t ≤ FX t then 1 else -1) t = (FX t - FY t) / 2 := by
      intro t
      obtain ⟨-, ha⟩ := mid_abs_of_indep FX FY FW FZ h t
      unfold branch; rw [ha]
      dsimp only
      split_ifs with c
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    refine ⟨fun s t hst => ?_, fun t => ?_⟩
    · rw [hB, hB, (mid_abs_of_indep FX FY FW FZ h t).1, (mid_abs_of_indep FX FY FW FZ h s).1]
      have h1 := hX.1 hst.le
      have h2 := hY.1 hst.le
      rw [abs_le]
      constructor <;> linarith
    · rw [hB, (mid_abs_of_indep FX FY FW FZ h t).1]
      constructor <;> ring
  · rintro ⟨σ, hσ, -, hF⟩
    have hsq : ∀ t, branch FW FZ σ t ^ 2 = midM FW FZ t ^ 2 - FZ t := by
      intro t
      unfold branch
      rcases hσ t with c | c <;>
        · rw [c, mul_pow]; norm_num; exact absA_sq FW FZ hadm.1 t
    have hI := indep_of_sq FW FZ (branch FW FZ σ) hsq
    intro t
    rw [(hF t).1, (hF t).2]
    exact hI t


/-- The cdf of a probability law on `ℝ` is a cdf. -/
private lemma cdfOf_isCDF (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsCDF (cdfOf μ) := by
  have e : cdfOf μ = ⇑(ProbabilityTheory.cdf μ) := by
    funext t; rw [ProbabilityTheory.cdf_eq_real]; rfl
  rw [e]
  exact ⟨(ProbabilityTheory.cdf μ).mono, (ProbabilityTheory.cdf μ).right_continuous,
    ProbabilityTheory.tendsto_cdf_atBot μ, ProbabilityTheory.tendsto_cdf_atTop μ⟩

/-- A cdf is the cdf of a probability law on `ℝ`. -/
private lemma exists_law (F : ℝ → ℝ) (hF : IsCDF F) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ cdfOf μ = F := by
  obtain ⟨hm, hrc, hb, ht⟩ := hF
  let S : StieltjesFunction ℝ := ⟨F, hm, hrc⟩
  have hb' : Tendsto S atBot (𝓝 0) := hb
  have ht' : Tendsto S atTop (𝓝 1) := ht
  refine ⟨S.measure, S.isProbabilityMeasure hb' ht', ?_⟩
  funext t
  unfold cdfOf
  rw [measureReal_def, S.measure_Iic hb' t, sub_zero,
    ENNReal.toReal_ofReal (hm.le_of_tendsto hb t)]

/-- Theorem 4.2 (independent characterization): for cdfs `FW`, `FZ` with `FZ ≤ FW`, there exist
independent `X`, `Y` (a product of two probability laws on `ℝ`) whose minimum has cdf `FW` and
whose maximum has cdf `FZ` if and only if `(FW, FZ)` is feasible and admissible. -/
theorem theorem_4_2 (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ) (h47 : ∀ t, FZ t ≤ FW t) :
    (∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        cdfMin (μ.prod ν) = FW ∧ cdfMax (μ.prod ν) = FZ) ↔
      Admissible FW FZ := by
  constructor
  · rintro ⟨μ, ν, hμ, hν, hW', hZ'⟩
    have hI := eqn_4_1 μ ν
    rw [hW', hZ'] at hI
    exact (theorem_4_2_necessary _ _ FW FZ (cdfOf_isCDF μ) (cdfOf_isCDF ν) hI).1
  · intro hadm
    obtain ⟨c1, c2, c3⟩ := theorem_4_2_sufficient FW FZ hW hZ h47 hadm
    obtain ⟨μ, hμ, eμ⟩ := exists_law _ c1
    obtain ⟨ν, hν, eν⟩ := exists_law _ c2
    refine ⟨μ, ν, hμ, hν, ?_, ?_⟩
    · funext t
      have hI := eqn_4_1 μ ν t
      rw [eμ, eν] at hI
      rw [hI.1, (c3 t).1]
    · funext t
      have hI := eqn_4_1 μ ν t
      rw [eμ, eν] at hI
      rw [hI.2, (c3 t).2]

/-- Corollary 5.2 and the remarks after it. With
`Γ = inf over v ∈ [-1/2, 1/2]^m of max_{i,j} |R̂(t_i, t_j) - v_i v_j|`, the choice `v = 0` gives
`Γ ≤ 1/4` (because `|R̂| ≤ 1/4`), and `Γ ≥ max_i (-R̂(t_i, t_i))_+`. The probability bound
`Pr{Γ_n > 3 ε_K} ≤ α` of Corollary 5.2 itself is not formalized here. -/
theorem coro_5_2_bounds (m : ℕ) (hm : 0 < m) (R : Fin m → Fin m → ℝ)
    (hR : ∀ i j, |R i j| ≤ 1 / 4) :
    (⨅ v : {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2}, ⨆ i, ⨆ j, |R i j - v.1 i * v.1 j|) ≤ 1 / 4 ∧
    ∀ i, max (-R i i) 0 ≤
      ⨅ v : {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2}, ⨆ i, ⨆ j, |R i j - v.1 i * v.1 j| := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let v0 : {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2} := ⟨0, fun i => by simp⟩
  have : Nonempty {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2} := ⟨v0⟩
  have hin : ∀ (v : {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2}) (i j : Fin m),
      |R i j - v.1 i * v.1 j| ≤ ⨆ i, ⨆ j, |R i j - v.1 i * v.1 j| := by
    intro v i j
    calc |R i j - v.1 i * v.1 j| ≤ ⨆ j, |R i j - v.1 i * v.1 j| :=
          le_ciSup (f := fun j => |R i j - v.1 i * v.1 j|) (Finite.bddAbove_range _) j
      _ ≤ ⨆ i, ⨆ j, |R i j - v.1 i * v.1 j| :=
          le_ciSup (f := fun i => ⨆ j, |R i j - v.1 i * v.1 j|) (Finite.bddAbove_range _) i
  have hbdd : BddBelow (Set.range fun v : {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2} =>
      ⨆ i, ⨆ j, |R i j - v.1 i * v.1 j|) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (abs_nonneg _).trans (hin v ⟨0, hm⟩ ⟨0, hm⟩)
  constructor
  · refine (ciInf_le hbdd v0).trans ?_
    refine ciSup_le fun i => ciSup_le fun j => ?_
    simpa [v0] using hR i j
  · intro i
    refine le_ciInf fun v => max_le ?_ ?_
    · refine le_trans ?_ (hin v i i)
      rw [abs_sub_comm]
      calc -R i i ≤ v.1 i * v.1 i - R i i := by linarith [mul_self_nonneg (v.1 i)]
        _ ≤ |v.1 i * v.1 i - R i i| := le_abs_self _
    · exact (abs_nonneg _).trans (hin v i i)

end HlibiciucLeahu2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open HlibiciucLeahu2026 in
theorem solution (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ)
    (hadm : Admissible FW FZ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = 1 ∨ σ t = -1)
    (hinc : ∀ s t, s < t → |branch FW FZ σ t - branch FW FZ σ s| ≤ midM FW FZ t - midM FW FZ s) :
    IsCDF (fun t => midM FW FZ t + branch FW FZ σ t) ∧
      IsCDF (fun t => midM FW FZ t - branch FW FZ σ t) ∧
      IndepExtrema (fun t => midM FW FZ t + branch FW FZ σ t)
        (fun t => midM FW FZ t - branch FW FZ σ t) FW FZ := by
  apply HlibiciucLeahu2026.theorem_4_3_cdfs_arch <;> assumption
