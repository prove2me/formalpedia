-- Prove2me | solution 1 for RamanujanNotebooks.entry_13_17
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-06T02:59:16.344486+00:00
-- url     : https://prove2.me/submissions/deceaeb6-1018-49ae-b76d-a2eff5e197ee

import Mathlib

/-!
# Abel–Plana summation formula on a finite range (Ramanujan's notebooks, entry 13.17)

The contour argument is ported from TauCeti `TauCeti/Analysis/Asymptotics/Sum/AbelPlana/Basic.lean`
(Copyright (c) 2026 The Tau Ceti contributors, Apache-2.0, commit
e3093e52ec5887867da7cf84712da9d717e8d4c4), adapted to natural endpoints, to analyticity on the closed
strip, and to integrability of the *combined* boundary integrand instead of each boundary integrand.
Small helper lemmas from the files TauCeti imports are re-proved here.
-/

open Complex Filter intervalIntegral MeasureTheory Set
open scoped ComplexConjugate Interval Real Topology

namespace AbelPlanaPort

/-! ### Small helpers -/

theorem exp_neg_two_pi_mul_I_mul_eq_one_iff {z : ℂ} : cexp (-2 * π * I * z) = 1 ↔ ∃ m : ℤ, z = m := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have h2 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    apply mul_left_cancel₀ h2
    push_cast
    linear_combination -hm
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    subst hm
    push_cast
    ring

theorem exp_neg_two_pi_mul_I_mul_add_natCast (z : ℂ) (k : ℕ) :
    cexp (-(2 * π * I * (z + k))) = cexp (-(2 * π * I * z)) := by
  have hsplit : -(2 * π * I * (z + k)) = ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) + -(2 * π * I * z) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

@[simp]
theorem exp_neg_two_pi_mul_I_mul_natCast_add_mul_I (k : ℕ) (y : ℝ) :
    cexp (-(2 * π * I * ((k : ℂ) + (y : ℂ) * I))) = (Real.exp (2 * π * y) : ℂ) := by
  rw [add_comm (k : ℂ), exp_neg_two_pi_mul_I_mul_add_natCast]
  have hy : -(2 * π * I * ((y : ℂ) * I)) = ((2 * π * y : ℝ) : ℂ) := by
    calc -(2 * π * I * ((y : ℂ) * I)) = -2 * (π : ℂ) * (y : ℂ) * (I * I) := by ring
      _ = ((2 * π * y : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
  rw [hy, Complex.ofReal_exp]

theorem exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    cexp (-2 * π * I * z) ≠ 1 := fun h => by
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  exact hz (by simp)

theorem exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo {z : ℂ} (j : ℕ)
    (hz : z.re ∈ Set.Ioo (j : ℝ) (j + 1)) : cexp (-2 * π * I * z) ≠ 1 := fun h => by
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  have h1 : (j : ℝ) < m := by simpa using hz.1
  have h2 : (m : ℝ) < (j : ℝ) + 1 := by simpa using hz.2
  have h1' : (j : ℤ) < m := by exact_mod_cast h1
  have h2' : m < (j : ℤ) + 1 := by exact_mod_cast h2
  omega

theorem exp_neg_two_pi_mul_I_mul_natCast_add_ne_one_of_abs_re_lt_one (k : ℕ) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : |w.re| < 1) : cexp (-2 * π * I * ((k : ℂ) + w)) ≠ 1 := by
  simp only [add_comm (k : ℂ), neg_mul, exp_neg_two_pi_mul_I_mul_add_natCast]
  simp only [← neg_mul]
  intro h
  obtain ⟨m, rfl⟩ := exp_neg_two_pi_mul_I_mul_eq_one_iff.mp h
  rw [Complex.intCast_re] at hw1
  exact hw0 (by exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast hw1))

theorem norm_bounds_of_abs_re_le_of_abs_im_le (w : ℂ) (ε : ℝ) (hre : |w.re| ≤ ε)
    (him : |w.im| ≤ ε) (hside : |w.re| = ε ∨ |w.im| = ε) :
    ε ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ε := by
  refine ⟨?_, (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)⟩
  rcases hside with h | h
  · exact h ▸ Complex.abs_re_le_norm w
  · exact h ▸ Complex.abs_im_le_norm w

theorem one_sub_exp_neg_mul_exp_le_exp_sub_one {s t : ℝ} (hst : s ≤ t) :
    (1 - Real.exp (-s)) * Real.exp t ≤ Real.exp t - 1 := by
  have : Real.exp t - 1 = (1 - Real.exp (-t)) * Real.exp t := by
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [this]
  gcongr

theorem mapsTo_conj_verticalStrip (a b : ℝ) :
    MapsTo (starRingEnd ℂ) (Complex.HadamardThreeLines.verticalStrip a b)
      (Complex.HadamardThreeLines.verticalStrip a b) :=
  fun z hz => by
    simpa [Complex.HadamardThreeLines.verticalStrip] using hz

theorem mapsTo_conj_verticalClosedStrip (a b : ℝ) :
    MapsTo (starRingEnd ℂ) (Complex.HadamardThreeLines.verticalClosedStrip a b)
      (Complex.HadamardThreeLines.verticalClosedStrip a b) :=
  fun z hz => by
    simpa [Complex.HadamardThreeLines.verticalClosedStrip] using hz

theorem continuousOn_conj_conj_of_symmetric {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hf : ContinuousOn f Ω) :
    ContinuousOn (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) Ω :=
  Complex.continuous_conj.comp_continuousOn (hf.comp Complex.continuous_conj.continuousOn hΩ)

theorem differentiableOn_conj_conj_of_symmetric {f : ℂ → ℂ} {a b : ℝ}
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b)) :
    DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f ((starRingEnd ℂ) z)))
      (Complex.HadamardThreeLines.verticalStrip a b) := by
  intro z hz
  have hopen : IsOpen (Complex.HadamardThreeLines.verticalStrip a b) :=
    isOpen_Ioo.preimage Complex.continuous_re
  have h1 : DifferentiableAt ℂ f (starRingEnd ℂ z) :=
    (hf _ (mapsTo_conj_verticalStrip a b hz)).differentiableAt
      (hopen.mem_nhds (mapsTo_conj_verticalStrip a b hz))
  exact (differentiableAt_conj_conj_iff.mpr h1).differentiableWithinAt

/-- FTC for `t ↦ (z₀ + t d)⁻¹ d` along a real segment on which a rotation `u` stays in the slit
plane. -/
theorem integral_inv_linear_mul_eq_log_sub {u z₀ d : ℂ} {a₀ b₀ : ℝ}
    (hslit : ∀ t ∈ Set.uIcc a₀ b₀, u * (z₀ + (t : ℂ) * d) ∈ Complex.slitPlane) :
    ∫ t in a₀..b₀, (z₀ + (t : ℂ) * d)⁻¹ * d =
      Complex.log (u * (z₀ + (b₀ : ℂ) * d)) - Complex.log (u * (z₀ + (a₀ : ℂ) * d)) := by
  have hne : ∀ t ∈ Set.uIcc a₀ b₀, u ≠ 0 ∧ z₀ + (t : ℂ) * d ≠ 0 := fun t ht =>
    mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hslit t ht))
  have hderiv : ∀ t ∈ Set.uIcc a₀ b₀,
      HasDerivAt (fun t : ℝ => Complex.log (u * (z₀ + (t : ℂ) * d)))
        ((z₀ + (t : ℂ) * d)⁻¹ * d) t := by
    intro t ht
    have hlin : HasDerivAt (fun t : ℝ => u * (z₀ + (t : ℂ) * d)) (u * d) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add z₀).const_mul u
    have := (Complex.hasDerivAt_log (hslit t ht)).comp t hlin
    refine this.congr_deriv ?_
    obtain ⟨hu, hz⟩ := hne t ht
    field_simp
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  exact (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.inv₀
        (hne t ht).2).mul continuousAt_const).continuousWithinAt

/-- Sum identity for the trapezoid rule. -/
theorem sum_Ico_half_add_half {a n : ℕ} (g : ℕ → ℂ) (han : a ≤ n) :
    ∑ j ∈ Finset.Ico a n, (g j / 2 + g (j + 1) / 2) =
      (∑ j ∈ Finset.Icc a n, g j) - g a / 2 - g n / 2 := by
  induction n, han using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih, Finset.sum_Icc_succ_top (by omega)]
    ring


/-! ### Kernel identities and pole avoidance -/

/-- Upper-half-plane Abel–Plana integrand `f(z) / (e^{-2πiz} - 1)`. -/
private noncomputable def abelPlanaUpper (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z / (cexp (-2 * π * I * z) - 1)

/-- The nonzero constant `-2 * π * I`. -/
private theorem neg_two_pi_I_ne_zero : (-2 * π * I : ℂ) ≠ 0 := by
  simp [neg_mul]

/-- On `(j, j + 1)`, combining `g₊` with the conjugate of `g₊` for `conj ∘ f ∘ conj` gives
`-f(x)`. -/
private theorem abelPlanaUpper_add_conj_comp (f : ℂ → ℂ) {x : ℝ} (j : ℕ)
    (hx : x ∈ Ioo (j : ℝ) (j + 1)) :
    abelPlanaUpper f x + conj (abelPlanaUpper (fun z => conj (f (conj z))) x) = -f x := by
  dsimp only [abelPlanaUpper]
  simp only [map_div₀, map_sub, map_one, map_ofNat, Complex.conj_ofReal, starRingEnd_self_apply,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I]
  set w : ℂ := cexp (-2 * π * I * (x : ℂ))
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr
    (exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo j (by simpa using hx))
  have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hw1).symm
  have hpos : cexp (-2 * ↑π * -I * ↑x) = w⁻¹ := by rw [← Complex.exp_neg]; congr 1; ring
  rw [hpos]
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have : w⁻¹ - 1 ≠ 0 := fun h0 => hw1 (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h0)))
  field_simp
  ring

/-! ### Finite-`(ε, T)` upper contour identity -/

/-- Upper-right quarter-box indent around an integer `k`: horizontal top `[k, k + ε] + iε` minus
vertical right `k + ε + i[0, ε]`. -/
private noncomputable def upperRightCap (f : ℂ → ℂ) (k : ℕ) (ε : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..ε, abelPlanaUpper f ((k : ℂ) + t + ε * I)) -
    I * (∫ y in (0 : ℝ)..ε, abelPlanaUpper f ((k : ℂ) + ε + y * I))

/-- Upper-left quarter-box indent around an integer `k`: horizontal top `[k - ε, k] + iε` plus
vertical left `k - ε + i[0, ε]`. -/
private noncomputable def upperLeftCap (f : ℂ → ℂ) (k : ℕ) (ε : ℝ) : ℂ :=
  (∫ t in (-ε)..(0 : ℝ), abelPlanaUpper f ((k : ℂ) + t + ε * I)) +
    I * (∫ y in (0 : ℝ)..ε, abelPlanaUpper f ((k : ℂ) - ε + y * I))

/-- Cauchy's rectangle theorem for `abelPlanaUpper f` on any pole-free subrectangle
`[x₁, x₂] × [y₁, y₂]` of the strip `verticalClosedStrip a n`. -/
private theorem cauchy_rect_abelPlanaUpper {f : ℂ → ℂ} {a n : ℕ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx1 : (a : ℝ) ≤ x₁) (hx12 : x₁ ≤ x₂) (hx2 : x₂ ≤ n) (hy12 : y₁ ≤ y₂)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a n))
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n))
    (hne : ∀ z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂, cexp (-2 * π * I * z) ≠ 1) :
    ((∫ x in x₁..x₂, abelPlanaUpper f (x + y₁ * I)) -
      ∫ x in x₁..x₂, abelPlanaUpper f (x + y₂ * I)) +
      I * (∫ y in y₁..y₂, abelPlanaUpper f (x₂ + y * I)) -
      I * (∫ y in y₁..y₂, abelPlanaUpper f (x₁ + y * I)) = 0 := by
  let z₀ : ℂ := x₁ + y₁ * I
  let w₀ : ℂ := x₂ + y₂ * I
  have hz : z₀.re = x₁ ∧ z₀.im = y₁ ∧ w₀.re = x₂ ∧ w₀.im = y₂ := by simp [z₀, w₀]
  rcases hz with ⟨hzre, hzim, hwre, hwim⟩
  have hbox : ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) = Icc x₁ x₂ ×ℂ Icc y₁ y₂ := by
    rw [hzre, hwre, hzim, hwim, uIcc_of_le hx12, uIcc_of_le hy12]
  have hne' : ∀ z ∈ ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]), cexp (-2 * π * I * z) - 1 ≠ 0 :=
    fun z hz => sub_ne_zero.mpr (hne z (hbox ▸ hz))
  have hcont_r : ContinuousOn (abelPlanaUpper f) ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) :=
    (hcont.mono fun z hz => by rw [hbox] at hz; exact ⟨hx1.trans hz.1.1, hz.1.2.trans hx2⟩).div
      (by fun_prop) hne'
  have hopen : (Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
      Ioo (min z₀.im w₀.im) (max z₀.im w₀.im)) = Ioo x₁ x₂ ×ℂ Ioo y₁ y₂ := by
    rw [hzre, hwre, hzim, hwim, min_eq_left hx12, max_eq_right hx12,
      min_eq_left hy12, max_eq_right hy12]
  have hdiff_r : DifferentiableOn ℂ (abelPlanaUpper f)
      (Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
        Ioo (min z₀.im w₀.im) (max z₀.im w₀.im)) := by
    refine (hf.mono fun z hz => ?_).div (by fun_prop) fun z hz => hne' z ?_
    · rw [hopen] at hz; exact ⟨hx1.trans_lt hz.1.1, hz.1.2.trans_le hx2⟩
    · rw [hbox]; rw [hopen] at hz; exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  simpa only [hzre, hzim, hwre, hwim, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (abelPlanaUpper f) z₀ w₀ hcont_r hdiff_r

/-- Continuity of `x ↦ abelPlanaUpper f (x + ε * I)` across `[a, n]` for `ε ≠ 0`. -/
private theorem continuousOn_abelPlanaUpper_add_mul_I {f : ℂ → ℂ} {a n : ℕ} {ε : ℝ}
    (hε0 : ε ≠ 0) (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    ContinuousOn (fun x : ℝ => abelPlanaUpper f (x + ε * I)) (Icc (a : ℝ) n) :=
  (hcont.comp (by fun_prop) fun x hx => ⟨by simp [hx.1], by simp [hx.2]⟩).div (by fun_prop)
    fun _ _ => sub_ne_zero.mpr
      (exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero (by simp [hε0]))

/-- Rewriting a horizontal unit segment `∫_{j}^{j+1} g₊(x + iε) dx` via Cauchy's theorem on the
pole-free bottom rectangle `[j + ε, j + 1 - ε] × [0, ε]`. -/
private theorem upper_unit_strip_eq {f : ℂ → ℂ} {a n j : ℕ} {ε : ℝ}
    (hj : j ∈ Finset.Ico a n) (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a n))
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    ∫ x in (j : ℝ)..(j + 1), abelPlanaUpper f (x + ε * I) =
      (∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), abelPlanaUpper f x) +
        upperRightCap f j ε + upperLeftCap f (j + 1) ε := by
  obtain ⟨hja, hjn⟩ := Finset.mem_Ico.mp hj
  have hja' : (a : ℝ) ≤ j := by exact_mod_cast hja
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hle1 : (j : ℝ) + ε ≤ (j : ℝ) + 1 - ε := by linarith
  have hcauchy := cauchy_rect_abelPlanaUpper (by linarith) hle1 (by linarith) hε0.le hf hcont
    fun z hz => exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo j
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcauchy
  have hcont_line : ContinuousOn (fun x : ℝ => abelPlanaUpper f (x + ε * I))
      (Icc (j : ℝ) ((j : ℝ) + 1)) :=
    (continuousOn_abelPlanaUpper_add_mul_I hε0.ne' hcont).mono (Icc_subset_Icc hja' hjn')
  have hint1 := (hcont_line.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
    (μ := volume) (by linarith : (j : ℝ) ≤ (j : ℝ) + ε)
  have hint2 := (hcont_line.mono (Icc_subset_Icc (by linarith)
    (by linarith))).intervalIntegrable_of_Icc (μ := volume) hle1
  have hint3 := (hcont_line.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) (by linarith : (j : ℝ) + 1 - ε ≤ (j : ℝ) + 1)
  rw [← integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← integral_add_adjacent_intervals hint1 hint2]
  have hshiftR : ∫ x in (j : ℝ)..((j : ℝ) + ε), abelPlanaUpper f (x + ε * I) =
      ∫ t in (0 : ℝ)..ε, abelPlanaUpper f ((j : ℂ) + t + ε * I) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (integral_comp_add_right (fun x : ℝ => abelPlanaUpper f (x + ε * I)) (j : ℝ)
        (a := 0) (b := ε)).symm
  have hshiftL : ∫ x in ((j : ℝ) + 1 - ε)..((j : ℝ) + 1), abelPlanaUpper f (x + ε * I) =
      ∫ t in (-ε)..(0 : ℝ), abelPlanaUpper f (((j + 1 : ℕ) : ℂ) + t + ε * I) := by
    have h := (integral_comp_add_right (fun x : ℝ => abelPlanaUpper f (x + ε * I))
      ((j : ℝ) + 1) (a := -ε) (b := 0)).symm
    rw [neg_add_eq_sub, zero_add] at h
    exact h.trans (integral_congr fun t _ => by congr 1; push_cast; ring)
  have hcastR : (∫ y in (0 : ℝ)..ε, abelPlanaUpper f (↑((j : ℝ) + ε) + ↑y * I)) =
      ∫ y in (0 : ℝ)..ε, abelPlanaUpper f ((j : ℂ) + ε + y * I) :=
    integral_congr fun y _ => by congr 1; push_cast; ring
  have hcastL : (∫ y in (0 : ℝ)..ε, abelPlanaUpper f (↑((j : ℝ) + 1 - ε) + ↑y * I)) =
      ∫ y in (0 : ℝ)..ε, abelPlanaUpper f (((j + 1 : ℕ) : ℂ) - ε + y * I) :=
    integral_congr fun y _ => by congr 1; push_cast; ring
  rw [hcastR, hcastL] at hcauchy
  rw [hshiftR, hshiftL]
  dsimp only [upperRightCap, upperLeftCap]
  linear_combination -hcauchy

/-- Finite-`(ε, T)` upper contour identity combining `[a, n] × [ε, T]` with the `n - a` bottom
strips `[j + ε, j + 1 - ε] × [0, ε]`. -/
private theorem upper_rect_identity {f : ℂ → ℂ} {a n : ℕ} {ε T : ℝ}
    (han : a < n) (hε0 : 0 < ε) (hε2 : ε < 1 / 2) (hεT : ε ≤ T)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a n))
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    (∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), abelPlanaUpper f x) +
      (∑ j ∈ Finset.Ico a n, (upperRightCap f j ε + upperLeftCap f (j + 1) ε)) =
      (∫ x in (a : ℝ)..n, abelPlanaUpper f (x + T * I)) +
        I * (∫ y in ε..T, f (a + y * I) / (Real.exp (2 * π * y) - 1)) -
        I * (∫ y in ε..T, f (n + y * I) / (Real.exp (2 * π * y) - 1)) := by
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han.le
  have hcauchy := cauchy_rect_abelPlanaUpper le_rfl han' le_rfl hεT hf hcont fun z hz =>
    exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero (by linarith [hz.2.1])
  simp only [Complex.ofReal_natCast] at hcauchy
  have hcont_line := continuousOn_abelPlanaUpper_add_mul_I hε0.ne' hcont
  have hsum_units :
      (∑ j ∈ Finset.Ico a n, ∫ x in (j : ℝ)..((j : ℝ) + 1), abelPlanaUpper f (x + ε * I)) =
        (∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), abelPlanaUpper f x) +
          ∑ j ∈ Finset.Ico a n, (upperRightCap f j ε + upperLeftCap f (j + 1) ε) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [upper_unit_strip_eq hj hε0 hε2 hf hcont, add_assoc]
  have hsplit : ∫ x in (a : ℝ)..n, abelPlanaUpper f (x + ε * I) =
      ∑ j ∈ Finset.Ico a n, ∫ x in (j : ℝ)..((j : ℝ) + 1), abelPlanaUpper f (x + ε * I) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun j : ℕ => (j : ℝ))
      (f := fun x : ℝ => abelPlanaUpper f (x + ε * I)) (μ := volume) han.le fun j hj => by
        obtain ⟨hja, hjn⟩ := Set.mem_Ico.mp hj
        simpa [Nat.cast_add, Nat.cast_one] using
          (hcont_line.mono (Icc_subset_Icc (by exact_mod_cast hja)
            (by exact_mod_cast hjn))).intervalIntegrable_of_Icc
              (μ := volume) (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
    simpa [Nat.cast_add, Nat.cast_one] using hsum.symm
  have hvert : ∀ k : ℕ, (∫ y in ε..T, abelPlanaUpper f (k + y * I)) =
      ∫ y in ε..T, f (k + y * I) / (Real.exp (2 * π * y) - 1) :=
    fun k => integral_congr fun y _ => by simp [abelPlanaUpper]
  rw [hvert a, hvert n, hsplit, hsum_units] at hcauchy
  linear_combination hcauchy

/-! ### Horizontal decay as `T → +∞` and quarter-box limits as `ε → 0⁺` -/

/-- The top horizontal integral `∫_a^n g₊(x + iT) dx` vanishes as `T → +∞` under `hgrowth`. -/
private theorem tendsto_integral_abelPlanaUpper_atTop {f : ℂ → ℂ} {a n : ℕ} (han : a ≤ n)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ n →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (-(2 * π * y)) ≤ ε) :
    Tendsto (fun T : ℝ => ∫ x in (a : ℝ)..n, abelPlanaUpper f (x + T * I)) atTop (𝓝 0) := by
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hlen_pos : 0 < (n : ℝ) - a + 1 := by linarith
  have h1exp : 0 < 1 - Real.exp (-(2 * π)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.two_pi_pos))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T₀, hT₀⟩ := hgrowth (δ * (1 - Real.exp (-(2 * π))) / ((n : ℝ) - a + 1))
    (by positivity)
  refine Filter.eventually_atTop.mpr ⟨max T₀ 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := zero_lt_one.trans_le hT1
  rw [dist_zero_right]
  have hbound : ∀ x ∈ Ioc (a : ℝ) n, ‖abelPlanaUpper f (x + T * I)‖ ≤ δ / ((n : ℝ) - a + 1) := by
    intro x hx
    set z : ℂ := (x : ℂ) + (T : ℂ) * I
    have hsmall : ‖f z‖ * Real.exp (-(2 * π * T)) ≤
        δ * (1 - Real.exp (-(2 * π))) / ((n : ℝ) - a + 1) :=
      hT₀ T ((le_max_left _ _).trans hT) x hx.1.le hx.2
    have hden_ge : (1 - Real.exp (-(2 * π))) * Real.exp (2 * π * T) ≤
        ‖cexp (-2 * π * I * z) - 1‖ :=
      (one_sub_exp_neg_mul_exp_le_exp_sub_one
        (le_mul_of_one_le_right Real.two_pi_pos.le hT1)).trans
        (by simpa [Complex.norm_exp, z] using norm_sub_norm_le (cexp (-2 * π * I * z)) 1)
    rw [abelPlanaUpper, norm_div]
    calc
      ‖f z‖ / ‖cexp (-2 * π * I * z) - 1‖
          ≤ ‖f z‖ / ((1 - Real.exp (-(2 * π))) * Real.exp (2 * π * T)) := by gcongr
      _ = (‖f z‖ * Real.exp (-(2 * π * T))) / (1 - Real.exp (-(2 * π))) := by
        rw [div_mul_eq_div_div_swap, div_eq_mul_inv ‖f z‖, ← Real.exp_neg]
      _ ≤ (δ * (1 - Real.exp (-(2 * π))) / ((n : ℝ) - a + 1)) / (1 - Real.exp (-(2 * π))) := by
        gcongr
      _ = δ / ((n : ℝ) - a + 1) := by field_simp
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a : ℝ)) (b := n)
    (C := δ / ((n : ℝ) - a + 1)) fun x hx => hbound x (by rwa [uIoc_of_le han'] at hx)
  rw [abs_of_nonneg (sub_nonneg.mpr han')] at hint_norm
  refine hint_norm.trans_lt ?_
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ hlen_pos).mpr (by linarith)

/-- Evaluates a segment integral of the singular model `c / (-2πi * (z₀ + t d))` multiplied by
the segment direction `d`, factoring out `c / (-2πi)` and applying
`integral_inv_linear_mul_eq_log_sub`. -/
private theorem mul_integral_div_neg_two_pi_I_mul_linear (c d u z₀ : ℂ) {a₀ b₀ : ℝ}
    (hslit : ∀ t ∈ Set.uIcc a₀ b₀, u * (z₀ + (t : ℂ) * d) ∈ Complex.slitPlane) :
    d * (∫ t in a₀..b₀, c / (-2 * π * I * (z₀ + (t : ℂ) * d))) =
      (c / (-2 * π * I)) *
        (Complex.log (u * (z₀ + (b₀ : ℂ) * d)) - Complex.log (u * (z₀ + (a₀ : ℂ) * d))) := by
  have hrew : d * (∫ t in a₀..b₀, c / (-2 * π * I * (z₀ + (t : ℂ) * d))) =
      (c / (-2 * π * I)) * ∫ t in a₀..b₀, (z₀ + (t : ℂ) * d)⁻¹ * d := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact integral_congr fun _ _ => by rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
  rw [hrew, integral_inv_linear_mul_eq_log_sub hslit]

/-- Evaluates the shared corner-cancelled logarithm difference `(c / (-2πi)) * (log ε - log (ε i))`
to `c / 4`. -/
private theorem mul_log_sub_log_mul_I (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (c / (-2 * π * I)) * (Complex.log ε - Complex.log (ε * I)) = c / 4 := by
  rw [Complex.log_ofReal_mul hε I_ne_zero, Complex.ofReal_log hε.le, Complex.log_I,
    sub_add_cancel_left]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp; ring

/-- Exact evaluation of the singular model for the upper-right quarter-box indent. -/
private theorem upperRightCap_model (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (∫ t in (0 : ℝ)..ε, c / (-2 * π * I * ((t : ℂ) + ε * I))) -
      I * (∫ y in (0 : ℝ)..ε, c / (-2 * π * I * ((ε : ℂ) + y * I))) = c / 4 := by
  have h1 := mul_integral_div_neg_two_pi_I_mul_linear c 1 1 ((ε : ℂ) * I) (a₀ := 0) (b₀ := ε)
    fun t _ => Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hε.ne']))
  simp only [one_mul, mul_one, ofReal_zero, add_comm ((ε : ℂ) * I), zero_add] at h1
  have h2 := mul_integral_div_neg_two_pi_I_mul_linear c I 1 ε (a₀ := 0) (b₀ := ε)
    fun y _ => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hε]))
  simp only [one_mul, ofReal_zero, zero_mul, add_zero] at h2
  rw [h1, h2, ← mul_sub, sub_sub_sub_cancel_left]
  exact mul_log_sub_log_mul_I c hε

/-- Exact evaluation of the singular model for the upper-left quarter-box indent, using the rotated
branch `w ↦ log (-i * w)` on the second quadrant. -/
private theorem upperLeftCap_model (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (∫ t in (-ε)..(0 : ℝ), c / (-2 * π * I * ((t : ℂ) + ε * I))) +
      I * (∫ y in (0 : ℝ)..ε, c / (-2 * π * I * (-(ε : ℂ) + y * I))) = c / 4 := by
  have hrot1 : ∀ t : ℝ, -I * ((ε : ℂ) * I + (t : ℂ) * 1) = (ε : ℂ) - (t : ℂ) * I := fun t => by
    calc -I * ((ε : ℂ) * I + (t : ℂ) * 1) = -(t : ℂ) * I - (ε : ℂ) * (I * I) := by ring
      _ = (ε : ℂ) - (t : ℂ) * I := by rw [I_mul_I]; ring
  have hrot2 : ∀ y : ℝ, -I * (-(ε : ℂ) + (y : ℂ) * I) = (y : ℂ) + (ε : ℂ) * I := fun y => by
    calc -I * (-(ε : ℂ) + (y : ℂ) * I) = -(y : ℂ) * (I * I) + (ε : ℂ) * I := by ring
      _ = (y : ℂ) + (ε : ℂ) * I := by rw [I_mul_I]; ring
  have h1 := mul_integral_div_neg_two_pi_I_mul_linear c 1 (-I) ((ε : ℂ) * I) (a₀ := -ε) (b₀ := 0)
    fun t _ => Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hrot1]; simp [hε]))
  have hlog : (ε : ℂ) - -(ε : ℂ) * I = (ε : ℂ) + ε * I := by ring
  rw [hrot1, hrot1] at h1
  simp only [one_mul, mul_one, ofReal_zero, zero_mul, sub_zero, ofReal_neg, hlog,
    add_comm ((ε : ℂ) * I)] at h1
  have h2 := mul_integral_div_neg_two_pi_I_mul_linear c I (-I) (-ε) (a₀ := 0) (b₀ := ε)
    fun y _ => Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hrot2]; simp [hε.ne']))
  rw [hrot2, hrot2] at h2
  simp only [ofReal_zero, zero_add] at h2
  rw [h1, h2, ← mul_add, sub_add_sub_cancel]
  exact mul_log_sub_log_mul_I c hε

/-- Near an integer `k` in the strip `S`, `‖w‖ * ‖g₊(k + w) - f(k) / (-2πiw)‖ → 0` as `w → 0`. -/
private theorem tendsto_norm_mul_abelPlanaUpper_sub {f : ℂ → ℂ} {S : Set ℂ} {k : ℕ}
    (hk : (k : ℂ) ∈ S) (hcont : ContinuousOn f S) :
    Tendsto (fun w : ℂ => ‖w‖ * ‖abelPlanaUpper f ((k : ℂ) + w) - f k / (-2 * π * I * w)‖)
      (𝓝[{w : ℂ | w ≠ 0 ∧ (k : ℂ) + w ∈ S}] 0) (𝓝 0) := by
  have hc_ne : (-2 * π * I : ℂ) ≠ 0 := neg_two_pi_I_ne_zero
  have hinv : Tendsto (fun u : ℂ => u / (cexp u - 1)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa [div_eq_inv_mul] using
      ((Complex.hasDerivAt_exp 0).tendsto_slope_zero).inv₀ (by simp : cexp 0 ≠ 0)
  have hmap_u : Tendsto (fun w : ℂ => -2 * π * I * w)
      (𝓝[{w : ℂ | w ≠ 0 ∧ (k : ℂ) + w ∈ S}] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((by fun_prop : Continuous fun w : ℂ => -2 * π * I * w).tendsto' 0 0
        (mul_zero _)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with w hw using mul_ne_zero hc_ne hw.1)
  have hquot : Tendsto (fun w : ℂ => w / (cexp (-2 * π * I * w) - 1))
      (𝓝[{w : ℂ | w ≠ 0 ∧ (k : ℂ) + w ∈ S}] 0) (𝓝 (1 / (-2 * π * I))) :=
    ((hinv.comp hmap_u).div_const (-2 * π * I)).congr fun w => by
      dsimp only [Function.comp_apply]; rw [div_right_comm, mul_div_cancel_left₀ _ hc_ne]
  have hf_lim : Tendsto (fun w : ℂ => f ((k : ℂ) + w))
      (𝓝[{w : ℂ | w ≠ 0 ∧ (k : ℂ) + w ∈ S}] 0) (𝓝 (f k)) :=
    (hcont (k : ℂ) hk).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun w : ℂ => (k : ℂ) + w)
        (((by fun_prop : Continuous fun w : ℂ => (k : ℂ) + w).tendsto' 0 (k : ℂ)
          (add_zero _)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with _ hw using hw.2))
  have hprod : Tendsto (fun w : ℂ =>
      ‖f ((k : ℂ) + w) * (w / (cexp (-2 * π * I * w) - 1)) - f k / (-2 * π * I)‖)
      (𝓝[{w : ℂ | w ≠ 0 ∧ (k : ℂ) + w ∈ S}] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((hf_lim.mul hquot).sub_const (f k / (-2 * π * I))).norm
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  dsimp only [abelPlanaUpper]
  simp only [add_comm (k : ℂ), neg_mul, exp_neg_two_pi_mul_I_mul_add_natCast]
  rw [← norm_mul, mul_sub]
  congr 1
  have hw0 : w ≠ 0 := hw.1
  have h2pi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rcases em (cexp (-(2 * π * I * w)) - 1 = 0) with h0 | h0
  · rw [h0]; field_simp [hw0, h2pi]
  · field_simp [hw0, h2pi, h0]

/-- Along a family of segments `γ ε : [a₀ ε, b₀ ε] → ℂ` of length `ε` with `ε ≤ ‖γ ε t‖ ≤ 2 * ε`,
the integral of `abelPlanaUpper f (k + γ ε t)` minus its singular model tends to `0` as `ε → 0⁺`. -/
private theorem tendsto_integral_abelPlanaUpper_sub_zero {f : ℂ → ℂ} {S : Set ℂ} {k : ℕ}
    {a₀ b₀ : ℝ → ℝ} {γ : ℝ → ℝ → ℂ} (hk : (k : ℂ) ∈ S) (hcont : ContinuousOn f S)
    (hseg : ∀ ε ∈ Ioo (0 : ℝ) 1, b₀ ε - a₀ ε = ε ∧ Continuous (γ ε) ∧
      ∀ t ∈ Icc (a₀ ε) (b₀ ε), ε ≤ ‖γ ε t‖ ∧ ‖γ ε t‖ ≤ 2 * ε ∧ (k : ℂ) + γ ε t ∈ S) :
    Tendsto (fun ε : ℝ => (∫ t in a₀ ε..b₀ ε, abelPlanaUpper f ((k : ℂ) + γ ε t)) -
      ∫ t in a₀ ε..b₀ ε, f k / (-2 * π * I * γ ε t)) (𝓝[>] 0) (𝓝 0) := by
  have hc_ne : (-2 * π * I : ℂ) ≠ 0 := neg_two_pi_I_ne_zero
  have hlim := tendsto_norm_mul_abelPlanaUpper_sub hk hcont
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hball := hlim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  obtain ⟨r, hr, hball⟩ := hball
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨min (r / 3) (1 / 3), by positivity, fun ε hε_dist (hε : 0 < ε) => ?_⟩)
  have hε_lt : ε < min (r / 3) (1 / 3) := by simpa [Real.dist_eq, abs_of_pos hε] using hε_dist
  have hεr : ε < r / 3 := hε_lt.trans_le (min_le_left _ _)
  have hε3 : ε < 1 / 3 := hε_lt.trans_le (min_le_right _ _)
  obtain ⟨hlen, hγ, hsegε⟩ := hseg ε ⟨hε, by linarith⟩
  have hab : a₀ ε ≤ b₀ ε := by linarith
  have hint1 : IntervalIntegrable (fun t : ℝ => abelPlanaUpper f ((k : ℂ) + γ ε t))
      volume (a₀ ε) (b₀ ε) :=
    (ContinuousOn.div
      (hcont.comp (continuous_const.add hγ).continuousOn fun t ht => (hsegε t ht).2.2)
      (by fun_prop) fun t ht => sub_ne_zero.mpr
        (exp_neg_two_pi_mul_I_mul_natCast_add_ne_one_of_abs_re_lt_one k
          (norm_pos_iff.mp (hε.trans_le (hsegε t ht).1))
          ((Complex.abs_re_le_norm _).trans_lt ((hsegε t ht).2.1.trans_lt (by linarith)))))
      |>.intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t : ℝ => f k / (-2 * π * I * γ ε t))
      volume (a₀ ε) (b₀ ε) :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht =>
      mul_ne_zero hc_ne (norm_pos_iff.mp (hε.trans_le (hsegε t ht).1)))
      |>.intervalIntegrable_of_Icc hab
  rw [dist_zero_right, ← intervalIntegral.integral_sub hint1 hint2]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (δ / 2) / ε) fun t ht => by
    rw [uIoc_of_le hab] at ht
    obtain ⟨hlo, hhi, hS⟩ := hsegε t ⟨ht.1.le, ht.2⟩
    have hm := hball (by rw [dist_zero_right]; linarith)
      ⟨norm_pos_iff.mp (hε.trans_le hlo), hS⟩
    have hpt : ‖γ ε t‖ * ‖abelPlanaUpper f ((k : ℂ) + γ ε t) -
        f k / (-2 * π * I * γ ε t)‖ ≤ δ / 2 :=
      le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hm)
    exact ((le_div_iff₀' (hε.trans_le hlo)).mpr hpt).trans
      (div_le_div_of_nonneg_left (by positivity) hε hlo)
  rw [hlen, abs_of_pos hε, div_mul_cancel₀ _ hε.ne'] at hle
  exact hle.trans_lt (by linarith)

/-- Combines two side limits from `tendsto_integral_abelPlanaUpper_sub_zero` with weight `σ`
when their singular models sum to `f k / 4`. -/
private theorem tendsto_abelPlanaUpper_cap {f : ℂ → ℂ} {S : Set ℂ} {k : ℕ} {σ : ℂ}
    {a₁ b₁ a₂ b₂ : ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ → ℂ} (hk : (k : ℂ) ∈ S) (hcont : ContinuousOn f S)
    (hseg₁ : ∀ ε ∈ Ioo (0 : ℝ) 1, b₁ ε - a₁ ε = ε ∧ Continuous (γ₁ ε) ∧
      ∀ t ∈ Icc (a₁ ε) (b₁ ε), ε ≤ ‖γ₁ ε t‖ ∧ ‖γ₁ ε t‖ ≤ 2 * ε ∧ (k : ℂ) + γ₁ ε t ∈ S)
    (hseg₂ : ∀ ε ∈ Ioo (0 : ℝ) 1, b₂ ε - a₂ ε = ε ∧ Continuous (γ₂ ε) ∧
      ∀ t ∈ Icc (a₂ ε) (b₂ ε), ε ≤ ‖γ₂ ε t‖ ∧ ‖γ₂ ε t‖ ≤ 2 * ε ∧ (k : ℂ) + γ₂ ε t ∈ S)
    (hmodel : ∀ {ε : ℝ}, 0 < ε →
      (∫ t in a₁ ε..b₁ ε, f k / (-2 * π * I * γ₁ ε t)) +
        σ * (∫ t in a₂ ε..b₂ ε, f k / (-2 * π * I * γ₂ ε t)) = f k / 4) :
    Tendsto (fun ε : ℝ =>
      (∫ t in a₁ ε..b₁ ε, abelPlanaUpper f ((k : ℂ) + γ₁ ε t)) +
        σ * (∫ t in a₂ ε..b₂ ε, abelPlanaUpper f ((k : ℂ) + γ₂ ε t)))
      (𝓝[>] 0) (𝓝 (f k / 4)) := by
  have hb1 := tendsto_integral_abelPlanaUpper_sub_zero hk hcont hseg₁
  have hb2 := tendsto_integral_abelPlanaUpper_sub_zero hk hcont hseg₂
  have hcomb := (hb1.add (hb2.const_mul σ)).add_const (f k / 4)
  simp only [mul_zero, add_zero, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  linear_combination -(hmodel hε)

/-- Side estimate for a horizontal quarter-box segment `t ↦ t + ε i` (`t ∈ [a₀ ε, b₀ ε]`) near
an integer `k` inside `verticalClosedStrip a n`. -/
private theorem abelPlanaUpper_horizSeg {a n k : ℕ} {a₀ b₀ : ℝ → ℝ}
    (hseg : ∀ ε ∈ Ioo (0 : ℝ) 1, b₀ ε - a₀ ε = ε ∧
      ∀ t ∈ Icc (a₀ ε) (b₀ ε), |t| ≤ ε ∧ (a : ℝ) ≤ (k : ℝ) + t ∧ (k : ℝ) + t ≤ n) :
    ∀ ε ∈ Ioo (0 : ℝ) 1, b₀ ε - a₀ ε = ε ∧ Continuous (fun t : ℝ => (t : ℂ) + ε * I) ∧
      ∀ t ∈ Icc (a₀ ε) (b₀ ε), ε ≤ ‖(t : ℂ) + ε * I‖ ∧ ‖(t : ℂ) + ε * I‖ ≤ 2 * ε ∧
        (k : ℂ) + ((t : ℂ) + ε * I) ∈ Complex.HadamardThreeLines.verticalClosedStrip a n := by
  intro ε hε
  obtain ⟨hlen, hbd⟩ := hseg ε hε
  refine ⟨hlen, by fun_prop, fun t ht => ?_⟩
  obtain ⟨ht_abs, hlo_re, hhi_re⟩ := hbd t ht
  obtain ⟨hlo, hhi⟩ := norm_bounds_of_abs_re_le_of_abs_im_le ((t : ℂ) + ε * I) ε
    (by simpa using ht_abs) (by simp [abs_of_pos hε.1]) (Or.inr (by simp [abs_of_pos hε.1]))
  exact ⟨hlo, hhi, ⟨by simpa using hlo_re, by simpa using hhi_re⟩⟩

/-- Side estimate for a vertical quarter-box segment `y ↦ x ε + y i` (`y ∈ [0, ε]`) near an
integer `k` inside `verticalClosedStrip a n`. -/
private theorem abelPlanaUpper_vertSeg {a n k : ℕ} {x : ℝ → ℝ}
    (hseg : ∀ ε ∈ Ioo (0 : ℝ) 1, |x ε| = ε ∧ (a : ℝ) ≤ (k : ℝ) + x ε ∧ (k : ℝ) + x ε ≤ n) :
    ∀ ε ∈ Ioo (0 : ℝ) 1, ε - 0 = ε ∧ Continuous (fun y : ℝ => (x ε : ℂ) + y * I) ∧
      ∀ y ∈ Icc (0 : ℝ) ε, ε ≤ ‖(x ε : ℂ) + y * I‖ ∧ ‖(x ε : ℂ) + y * I‖ ≤ 2 * ε ∧
        (k : ℂ) + ((x ε : ℂ) + y * I) ∈ Complex.HadamardThreeLines.verticalClosedStrip a n := by
  intro ε hε
  obtain ⟨hx_abs, hlo_re, hhi_re⟩ := hseg ε hε
  refine ⟨sub_zero ε, by fun_prop, fun y hy => ?_⟩
  obtain ⟨hlo, hhi⟩ := norm_bounds_of_abs_re_le_of_abs_im_le ((x ε : ℂ) + y * I) ε
    (by simp [hx_abs]) (by simp [abs_of_nonneg hy.1, hy.2]) (Or.inl (by simp [hx_abs]))
  exact ⟨hlo, hhi, ⟨by simpa using hlo_re, by simpa using hhi_re⟩⟩

/-- Quarter-box limit `upperRightCap f j ε → f j / 4` as `ε → 0⁺` for `j ∈ [a, n)`. -/
private theorem tendsto_upperRightCap {f : ℂ → ℂ} {a n j : ℕ} (hj : j ∈ Finset.Ico a n)
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    Tendsto (fun ε : ℝ => upperRightCap f j ε) (𝓝[>] 0) (𝓝 (f j / 4)) := by
  obtain ⟨hja, hjn⟩ := Finset.mem_Ico.mp hj
  have hja' : (a : ℝ) ≤ j := by exact_mod_cast hja
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hjS : (j : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip a n :=
    ⟨by simpa using hja', by simp; linarith⟩
  have hcap := tendsto_abelPlanaUpper_cap hjS hcont (σ := -I)
    (abelPlanaUpper_horizSeg (a₀ := fun _ => 0) (b₀ := fun ε => ε) fun ε ⟨_, hε1⟩ =>
      ⟨sub_zero ε, fun t ht =>
        ⟨by simp [abs_of_nonneg ht.1, ht.2], by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (abelPlanaUpper_vertSeg (x := fun ε => ε) fun ε ⟨hε0, hε1⟩ =>
      ⟨abs_of_pos hε0, by linarith, by linarith⟩)
    fun {ε} hε => by simpa [sub_eq_add_neg, neg_mul] using upperRightCap_model (f j) hε
  simpa only [upperRightCap, sub_eq_add_neg, neg_mul, add_assoc] using hcap

/-- Quarter-box limit `upperLeftCap f (j + 1) ε → f (j + 1) / 4` as `ε → 0⁺` for `j ∈ [a, n)`. -/
private theorem tendsto_upperLeftCap {f : ℂ → ℂ} {a n j : ℕ} (hj : j ∈ Finset.Ico a n)
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    Tendsto (fun ε : ℝ => upperLeftCap f (j + 1) ε) (𝓝[>] 0) (𝓝 (f ((j + 1 : ℕ) : ℂ) / 4)) := by
  obtain ⟨hja, hjn⟩ := Finset.mem_Ico.mp hj
  let k : ℕ := j + 1
  have hka' : (a : ℝ) + 1 ≤ k := by
    have : (a : ℝ) ≤ j := by exact_mod_cast hja
    dsimp [k]; push_cast; linarith
  have hkn' : (k : ℝ) ≤ n := by dsimp [k]; exact_mod_cast hjn
  have hkS : (k : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip a n :=
    ⟨by simpa using (show (a : ℝ) ≤ k by linarith), by simpa using hkn'⟩
  have hcap := tendsto_abelPlanaUpper_cap hkS hcont (σ := I)
    (abelPlanaUpper_horizSeg (a₀ := fun ε => -ε) (b₀ := fun _ => 0) fun ε ⟨_, hε1⟩ =>
      ⟨by ring, fun t ht =>
        ⟨by rw [abs_of_nonpos ht.2]; linarith [ht.1], by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (abelPlanaUpper_vertSeg (x := fun ε => -ε) fun ε ⟨hε0, hε1⟩ =>
      ⟨by rw [abs_neg, abs_of_pos hε0], by linarith, by linarith⟩)
    fun {ε} hε => by simpa only [Complex.ofReal_neg] using upperLeftCap_model (f k) hε
  simpa only [upperLeftCap, k, sub_eq_add_neg, Complex.ofReal_neg, add_assoc] using hcap

/-- `∫_{j+ε}^{j+1-ε} f → ∫_j^{j+1} f` as `ε → 0⁺`. -/
private theorem tendsto_integral_shrink {f : ℂ → ℂ} {j : ℕ}
    (hint : IntervalIntegrable (fun x : ℝ => f x) volume (j : ℝ) ((j : ℝ) + 1)) :
    Tendsto (fun ε : ℝ => ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), f x) (𝓝[>] 0)
      (𝓝 (∫ x in (j : ℝ)..((j : ℝ) + 1), f x)) := by
  have hF : ContinuousOn (fun t : ℝ => ∫ x in (j : ℝ)..t, f x) (uIcc (j : ℝ) ((j : ℝ) + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  have hle : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have h1 : Tendsto (fun ε : ℝ => (j : ℝ) + 1 - ε) (𝓝[>] 0)
      (𝓝[uIcc (j : ℝ) ((j : ℝ) + 1)] ((j : ℝ) + 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => (j : ℝ) + 1 - ε) (𝓝 0) (𝓝 ((j : ℝ) + 1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      rw [uIcc_of_le hle]; exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
  have h2 : Tendsto (fun ε : ℝ => (j : ℝ) + ε) (𝓝[>] 0) (𝓝[uIcc (j : ℝ) ((j : ℝ) + 1)] (j : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => (j : ℝ) + ε) (𝓝 0) (𝓝 ((j : ℝ) + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      rw [uIcc_of_le hle]; exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
  have hlim := ((hF _ (by rw [uIcc_of_le hle]; exact ⟨hle, le_rfl⟩)).tendsto.comp h1).sub
    ((hF _ Set.left_mem_uIcc).tendsto.comp h2)
  simp only [integral_same, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hsub : ∀ t ∈ Icc (j : ℝ) ((j : ℝ) + 1), IntervalIntegrable (fun x : ℝ => f x) volume (j : ℝ) t :=
    fun t ht => hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc le_rfl ht.2)
  simp only [Function.comp_apply]
  exact integral_interval_sub_left (hsub _ ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩)
    (hsub _ ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩)

/-- Shrinking the punctured unit subintervals `[j + ε, j + 1 - ε]` to `[j, j + 1]` recovers
`- ∫_a^n f` as `ε → 0⁺`. -/
private theorem tendsto_neg_sum_integral_Ico {f : ℂ → ℂ} {a n : ℕ} (han : a < n)
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    Tendsto
      (fun ε : ℝ => - ∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), f x)
      (𝓝[>] 0) (𝓝 (- ∫ x in (a : ℝ)..n, f x)) := by
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han.le
  have hint : IntervalIntegrable (fun x : ℝ => f x) volume (a : ℝ) n :=
    (hcont.comp Complex.continuous_ofReal.continuousOn
      fun x hx => ⟨by simp [hx.1], by simp [hx.2]⟩).intervalIntegrable_of_Icc han'
  have hint : ∀ j ∈ Finset.Ico a n,
      IntervalIntegrable (fun x : ℝ => f x) volume (j : ℝ) ((j : ℝ) + 1) := fun j hj => by
    obtain ⟨hja, hjn⟩ := Finset.mem_Ico.mp hj
    have hja' : (a : ℝ) ≤ j := by exact_mod_cast hja
    have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    exact (hcont.comp Complex.continuous_ofReal.continuousOn
      (fun x hx => (⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩ :
        (x : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip a n))).intervalIntegrable_of_Icc
      (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
  have hsum : ∑ j ∈ Finset.Ico a n, ∫ x in (j : ℝ)..((j : ℝ) + 1), f x = ∫ x in (a : ℝ)..n, f x := by
    have := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun j : ℕ => (j : ℝ))
      (f := fun x : ℝ => f x) (μ := volume) han.le (fun j hj => by
        simpa using hint j (Finset.mem_Ico.mpr (Set.mem_Ico.mp hj)))
    simpa using this
  rw [← hsum, ← Finset.sum_neg_distrib]
  simp only [← Finset.sum_neg_distrib]
  exact tendsto_finsetSum _ fun j hj => (tendsto_integral_shrink (hint j hj)).neg

/-! ### General complex Abel–Plana formula and Schwarz-symmetric specialization -/

/-- Schwarz conjugate `z ↦ conj (f (conj z))` used to deduce the lower half-plane contour identity
from the upper half-plane one. -/
private noncomputable def schwarzConjFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (f (conj z))

/-- Combining the upper and conjugated lower quarter-box limits over `j ∈ [a, n)` yields the
trapezoidal sum `∑_{j=a}^n f(j) - f(a) / 2 - f(n) / 2` as `ε → 0⁺`. -/
private theorem tendsto_sum_abelPlana_caps {f : ℂ → ℂ} {a n : ℕ} (han : a < n)
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    Tendsto
      (fun ε : ℝ => ∑ j ∈ Finset.Ico a n,
        (upperRightCap f j ε + conj (upperRightCap (schwarzConjFun f) j ε) +
          upperLeftCap f (j + 1) ε + conj (upperLeftCap (schwarzConjFun f) (j + 1) ε)))
      (𝓝[>] 0) (𝓝 ((∑ j ∈ Finset.Icc a n, f j) - f a / 2 - f n / 2)) := by
  have hcont_conj : ContinuousOn (schwarzConjFun f)
      (Complex.HadamardThreeLines.verticalClosedStrip a n) :=
    continuousOn_conj_conj_of_symmetric
      (mapsTo_conj_verticalClosedStrip a n) hcont
  have htrap : ∑ j ∈ Finset.Ico a n, (f j / 2 + f ((j + 1 : ℕ) : ℂ) / 2) =
      (∑ j ∈ Finset.Icc a n, f j) - f a / 2 - f n / 2 := by
    exact sum_Ico_half_add_half (fun j : ℕ => f j) han.le
  rw [← htrap]
  refine tendsto_finsetSum _ fun j hj => ?_
  have hr2 := (Complex.continuous_conj.tendsto _).comp (tendsto_upperRightCap hj hcont_conj)
  have hl2 := (Complex.continuous_conj.tendsto _).comp (tendsto_upperLeftCap hj hcont_conj)
  have hsum4 := (((tendsto_upperRightCap hj hcont).add hr2).add
    (tendsto_upperLeftCap hj hcont)).add hl2
  have hval : f j / 4 + conj (schwarzConjFun f j / 4) + f ((j + 1 : ℕ) : ℂ) / 4 +
      conj (schwarzConjFun f ((j + 1 : ℕ) : ℂ) / 4) =
      f j / 2 + f ((j + 1 : ℕ) : ℂ) / 2 := by
    dsimp only [schwarzConjFun]
    simp only [map_div₀, map_ofNat, map_natCast, starRingEnd_self_apply]; ring
  rwa [hval] at hsum4

/-- Pairing the upper and conjugated lower integrands along a pole-free real segment
`[j + ε, j + 1 - ε]` yields `- ∫_{j + ε}^{j + 1 - ε} f`. -/
private theorem real_seg_add_conj_eq {f : ℂ → ℂ} {a n j : ℕ} {ε : ℝ}
    (hj : j ∈ Finset.Ico a n) (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    (∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), abelPlanaUpper f x) +
      conj (∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), abelPlanaUpper (schwarzConjFun f) x) =
    - ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), f x := by
  obtain ⟨hja, hjn⟩ := Finset.mem_Ico.mp hj
  have hja' : (a : ℝ) ≤ j := by exact_mod_cast hja
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hle1 : (j : ℝ) + ε ≤ (j : ℝ) + 1 - ε := by linarith
  have hc : ∀ {g : ℂ → ℂ},
      ContinuousOn g (Complex.HadamardThreeLines.verticalClosedStrip a n) →
      ContinuousOn (fun x : ℝ => abelPlanaUpper g x) (Icc ((j : ℝ) + ε) ((j : ℝ) + 1 - ε)) :=
    fun hg => (hg.comp (by fun_prop) fun x hx =>
      ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩).div (by fun_prop) fun x hx =>
        sub_ne_zero.mpr (exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo j
          ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩)
  have hc1 := (hc hcont).intervalIntegrable_of_Icc (μ := volume) hle1
  have hc2 : IntervalIntegrable
      (fun x : ℝ => conj (abelPlanaUpper (schwarzConjFun f) x)) volume _ _ :=
    (Complex.continuous_conj.comp_continuousOn
      (hc (continuousOn_conj_conj_of_symmetric
        (mapsTo_conj_verticalClosedStrip a n)
        hcont))).intervalIntegrable_of_Icc (μ := volume) hle1
  rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_add hc1 hc2,
    ← intervalIntegral.integral_neg]
  refine integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hle1] at hx
  exact abelPlanaUpper_add_conj_comp f j ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Pairing the upper and conjugated lower vertical boundary integrals on `[ε, T]` along
`Re z = k`. -/
private theorem vert_seg_add_conj_eq {f : ℂ → ℂ} {a n k : ℕ} {ε T : ℝ}
    (hε0 : 0 < ε) (hεT : ε ≤ T) (hka : (a : ℝ) ≤ k) (hkn : (k : ℝ) ≤ n)
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    I * (∫ y in ε..T, f (k + y * I) / (Real.exp (2 * π * y) - 1)) +
      (-I) * conj (∫ y in ε..T, schwarzConjFun f (k + y * I) / (Real.exp (2 * π * y) - 1)) =
    I * (∫ y in ε..T, (f (k + y * I) - f (k - y * I)) / (Real.exp (2 * π * y) - 1)) := by
  have hden_ne : ∀ y ∈ Icc ε T, ((Real.exp (2 * π * y) : ℂ) - 1) ≠ 0 := fun y hy => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr
      (Real.one_lt_exp_iff.mpr (mul_pos Real.two_pi_pos (hε0.trans_le hy.1))).ne')
  have hv : ∀ {g : ℂ → ℂ},
      ContinuousOn g (Complex.HadamardThreeLines.verticalClosedStrip a n) →
      ContinuousOn (fun y : ℝ => g (k + y * I) / (Real.exp (2 * π * y) - 1)) (Icc ε T) :=
    fun hg => (hg.comp (by fun_prop) fun _ _ => ⟨by simp [hka], by simp [hkn]⟩).div
      (by fun_prop) hden_ne
  have hv1 := (hv hcont).intervalIntegrable_of_Icc (μ := volume) hεT
  have hv2 : IntervalIntegrable
      (fun y : ℝ => conj (schwarzConjFun f (k + y * I) / (Real.exp (2 * π * y) - 1))) volume _ _ :=
    (Complex.continuous_conj.comp_continuousOn
      (hv (continuousOn_conj_conj_of_symmetric
        (mapsTo_conj_verticalClosedStrip a n)
        hcont))).intervalIntegrable_of_Icc (μ := volume) hεT
  rw [← intervalIntegral.intervalIntegral_conj, neg_mul, ← sub_eq_add_neg, ← mul_sub,
    ← intervalIntegral.integral_sub hv1 hv2]
  exact congrArg (I * ·) (integral_congr fun y _ => by
    dsimp only [schwarzConjFun]
    simp only [map_div₀, map_sub, map_one, Complex.conj_ofReal, starRingEnd_self_apply,
      map_add, map_natCast, map_mul, Complex.conj_I, mul_neg, ← sub_eq_add_neg, sub_div])

/-- Finite-`(ε, T)` combined upper and lower contour identity obtained by pairing `f` with
`schwarzConjFun f`. -/
private theorem combined_rect_identity {f : ℂ → ℂ} {a n : ℕ} {ε T : ℝ}
    (han : a < n) (hε0 : 0 < ε) (hε2 : ε < 1 / 2) (hεT : ε ≤ T)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a n))
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    (∫ x in (a : ℝ)..n, abelPlanaUpper f (x + T * I)) +
      conj (∫ x in (a : ℝ)..n, abelPlanaUpper (schwarzConjFun f) (x + T * I)) +
      I * (∫ y in ε..T, (f (a + y * I) - f (a - y * I)) / (Real.exp (2 * π * y) - 1)) -
      I * (∫ y in ε..T, (f (n + y * I) - f (n - y * I)) / (Real.exp (2 * π * y) - 1)) =
    (- ∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), f x) +
      (∑ j ∈ Finset.Ico a n,
        (upperRightCap f j ε + conj (upperRightCap (schwarzConjFun f) j ε) +
          upperLeftCap f (j + 1) ε + conj (upperLeftCap (schwarzConjFun f) (j + 1) ε))) := by
  have hu1 := upper_rect_identity han hε0 hε2 hεT hf hcont
  have hu2 := congrArg (starRingEnd ℂ)
    (upper_rect_identity (f := schwarzConjFun f) han hε0 hε2 hεT
      (differentiableOn_conj_conj_of_symmetric hf)
      (continuousOn_conj_conj_of_symmetric
        (mapsTo_conj_verticalClosedStrip a n) hcont))
  simp only [map_add, map_sub, map_sum, map_mul, Complex.conj_I] at hu2
  have hcomb := congrArg₂ (· + ·) hu1 hu2
  have hsum_real :
      (∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), abelPlanaUpper f x) +
        ∑ j ∈ Finset.Ico a n,
          conj (∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), abelPlanaUpper (schwarzConjFun f) x) =
      - ∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), f x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => real_seg_add_conj_eq hj hε0 hε2 hcont
  have hsum_caps :
      (∑ j ∈ Finset.Ico a n, (upperRightCap f j ε + upperLeftCap f (j + 1) ε)) +
        ∑ j ∈ Finset.Ico a n, (conj (upperRightCap (schwarzConjFun f) j ε) +
          conj (upperLeftCap (schwarzConjFun f) (j + 1) ε)) =
      ∑ j ∈ Finset.Ico a n,
        (upperRightCap f j ε + conj (upperRightCap (schwarzConjFun f) j ε) +
          upperLeftCap f (j + 1) ε + conj (upperLeftCap (schwarzConjFun f) (j + 1) ε)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han.le
  linear_combination -hcomb + hsum_real + hsum_caps -
    vert_seg_add_conj_eq hε0 hεT le_rfl han' hcont +
    vert_seg_add_conj_eq hε0 hεT han' le_rfl hcont


/-- The two vertical integrals of `combined_rect_identity` merge into one integral of the combined
integrand. -/
private theorem integral_combined_eq {f : ℂ → ℂ} {a n : ℕ} {ε T : ℝ}
    (hε0 : 0 < ε) (hεT : ε ≤ T) (han : a ≤ n)
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n)) :
    ∫ y in ε..T, (f (n + y * I) - f (n - y * I) - f (a + y * I) + f (a - y * I)) /
        ((Real.exp (2 * π * y) : ℂ) - 1) =
      (∫ y in ε..T, (f (n + y * I) - f (n - y * I)) / (Real.exp (2 * π * y) - 1)) -
        ∫ y in ε..T, (f (a + y * I) - f (a - y * I)) / (Real.exp (2 * π * y) - 1) := by
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hden_ne : ∀ y ∈ Icc ε T, ((Real.exp (2 * π * y) : ℂ) - 1) ≠ 0 := fun y hy => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr
      (Real.one_lt_exp_iff.mpr (mul_pos Real.two_pi_pos (hε0.trans_le hy.1))).ne')
  have hv : ∀ k : ℕ, (a : ℝ) ≤ k → (k : ℝ) ≤ n →
      IntervalIntegrable (fun y : ℝ => (f (k + y * I) - f (k - y * I)) /
        ((Real.exp (2 * π * y) : ℂ) - 1)) volume ε T := fun k hka hkn => by
    refine ContinuousOn.intervalIntegrable_of_Icc hεT (ContinuousOn.div (ContinuousOn.sub ?_ ?_)
      (by fun_prop) hden_ne)
    · exact hcont.comp (by fun_prop) fun _ _ => ⟨by simpa using hka, by simpa using hkn⟩
    · exact hcont.comp (by fun_prop) fun _ _ => ⟨by simpa using hka, by simpa using hkn⟩
  rw [← intervalIntegral.integral_sub (hv n han' le_rfl) (hv a le_rfl han')]
  refine integral_congr fun y _ => ?_
  ring

/-- Finite-`T`, fixed-`ε` identity with the combined vertical integral, then `T → ∞`. -/
private theorem combined_strip_identity {f : ℂ → ℂ} {a n : ℕ} {ε : ℝ}
    (han : a < n) (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a n))
    (hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n))
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ n →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (-(2 * π * y)) ≤ ε ∧
      ‖f ((x : ℂ) - (y : ℂ) * I)‖ * Real.exp (-(2 * π * y)) ≤ ε)
    (hint : IntegrableOn (fun y : ℝ =>
      (f (n + y * I) - f (n - y * I) - f (a + y * I) + f (a - y * I)) /
        ((Real.exp (2 * π * y) : ℂ) - 1)) (Ioi 0)) :
    (- ∑ j ∈ Finset.Ico a n, ∫ x in ((j : ℝ) + ε)..((j : ℝ) + 1 - ε), f x) +
      (∑ j ∈ Finset.Ico a n,
        (upperRightCap f j ε + conj (upperRightCap (schwarzConjFun f) j ε) +
          upperLeftCap f (j + 1) ε + conj (upperLeftCap (schwarzConjFun f) (j + 1) ε))) =
    -I * ∫ y in Ioi ε, (f (n + y * I) - f (n - y * I) - f (a + y * I) + f (a - y * I)) /
        ((Real.exp (2 * π * y) : ℂ) - 1) := by
  have hlim_top1 := tendsto_integral_abelPlanaUpper_atTop han.le
    (fun δ hδ => by
      obtain ⟨Y, hY⟩ := hgrowth δ hδ
      exact ⟨Y, fun y hy x hx1 hx2 => (hY y hy x hx1 hx2).1⟩)
  have hlim_top2 := (Complex.continuous_conj.tendsto 0).comp
    (tendsto_integral_abelPlanaUpper_atTop (f := schwarzConjFun f) han.le
      (fun δ hδ => by
        obtain ⟨Y, hY⟩ := hgrowth δ hδ
        refine ⟨Y, fun y hy x hx1 hx2 => ?_⟩
        have : ‖schwarzConjFun f ((x : ℂ) + (y : ℂ) * I)‖ = ‖f ((x : ℂ) - (y : ℂ) * I)‖ := by
          simp [schwarzConjFun, sub_eq_add_neg]
        rw [this]
        exact (hY y hy x hx1 hx2).2))
  have hlim_v :=
    intervalIntegral_tendsto_integral_Ioi ε (hint.mono_set (Ioi_subset_Ioi hε0.le)) tendsto_id
  have hlim_lhs := (hlim_top1.add hlim_top2).sub (hlim_v.const_mul I)
  simp only [map_zero, zero_add] at hlim_lhs
  have han0 : a ≤ n := han.le
  refine (tendsto_nhds_unique (hlim_lhs.congr' ?_) tendsto_const_nhds).symm.trans (by ring)
  filter_upwards [eventually_ge_atTop ε] with T hεT
  have := combined_rect_identity han hε0 hε2 hεT hf hcont
  simp only [Function.comp_apply, id]
  rw [integral_combined_eq hε0 hεT han0 hcont]
  linear_combination this

/-- The combined identity at fixed `ε`, then `ε → 0⁺`: the Abel–Plana formula under pointwise
analyticity on the closed strip. -/
private theorem abelPlana_core {f : ℂ → ℂ} {a n : ℕ} (han : a < n)
    (hfat : ∀ z : ℂ, (a : ℝ) ≤ z.re → z.re ≤ n → AnalyticAt ℂ f z)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ n →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (-(2 * π * y)) ≤ ε ∧
      ‖f ((x : ℂ) - (y : ℂ) * I)‖ * Real.exp (-(2 * π * y)) ≤ ε)
    (hint : IntegrableOn (fun y : ℝ =>
      (f (n + y * I) - f (n - y * I) - f (a + y * I) + f (a - y * I)) /
        ((Real.exp (2 * π * y) : ℂ) - 1)) (Ioi 0)) :
    ∑ j ∈ Finset.Icc a n, f j =
      (∫ x in (a : ℝ)..n, f x) + (f a + f n) / 2 -
        I * ∫ y in Ioi (0 : ℝ), (f (n + y * I) - f (n - y * I) - f (a + y * I) + f (a - y * I)) /
          ((Real.exp (2 * π * y) : ℂ) - 1) := by
  have hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a n) :=
    fun z hz => (hfat z hz.1.le hz.2.le).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip a n) :=
    fun z hz => (hfat z hz.1 hz.2).continuousAt.continuousWithinAt
  have hlim_seg := tendsto_neg_sum_integral_Ico han hcont
  have hlim_caps := tendsto_sum_abelPlana_caps han hcont
  have hlim_rhs := (hint.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto.const_mul
    (-I)
  have heq_ev := Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    fun ε hε => combined_strip_identity han hε.1 hε.2 hf hcont hgrowth hint
  have := tendsto_nhds_unique ((hlim_seg.add hlim_caps).congr' heq_ev) hlim_rhs
  linear_combination this

end AbelPlanaPort

namespace RamanujanNotebooks

theorem entry_13_17 (φ : ℂ → ℂ) (a n : ℕ) (han : a ≤ n)
    (hφ : ∀ z : ℂ, (a : ℝ) ≤ z.re → z.re ≤ (n : ℝ) → AnalyticAt ℂ φ z)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (n : ℝ) →
      ‖φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-(2 * Real.pi * y)) ≤ ε ∧
      ‖φ ((x : ℂ) - (y : ℂ) * Complex.I)‖ * Real.exp (-(2 * Real.pi * y)) ≤ ε)
    (hint : MeasureTheory.IntegrableOn
      (fun u : ℝ => (φ ((n : ℂ) + (u : ℂ) * Complex.I) - φ ((n : ℂ) - (u : ℂ) * Complex.I)
          - φ ((a : ℂ) + (u : ℂ) * Complex.I) + φ ((a : ℂ) - (u : ℂ) * Complex.I))
          / ((Real.exp (2 * Real.pi * u) : ℂ) - 1)) (Set.Ioi (0 : ℝ))) :
    ∑ k ∈ Finset.Icc a n, φ (k : ℂ)
      = (∫ u in (a : ℝ)..(n : ℝ), φ (u : ℂ)) + (φ (a : ℂ) + φ (n : ℂ)) / 2
        - Complex.I * ∫ u in Set.Ioi (0 : ℝ),
            (φ ((n : ℂ) + (u : ℂ) * Complex.I) - φ ((n : ℂ) - (u : ℂ) * Complex.I)
              - φ ((a : ℂ) + (u : ℂ) * Complex.I) + φ ((a : ℂ) - (u : ℂ) * Complex.I))
            / ((Real.exp (2 * Real.pi * u) : ℂ) - 1) := by
  rcases han.lt_or_eq with han | rfl
  · exact AbelPlanaPort.abelPlana_core han hφ hdecay hint
  · simp

end RamanujanNotebooks

theorem solution (φ : ℂ → ℂ) (a n : ℕ) (han : a ≤ n)
    (hφ : ∀ z : ℂ, (a : ℝ) ≤ z.re → z.re ≤ (n : ℝ) → AnalyticAt ℂ φ z)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (n : ℝ) →
      ‖φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-(2 * Real.pi * y)) ≤ ε ∧
      ‖φ ((x : ℂ) - (y : ℂ) * Complex.I)‖ * Real.exp (-(2 * Real.pi * y)) ≤ ε)
    (hint : MeasureTheory.IntegrableOn
      (fun u : ℝ => (φ ((n : ℂ) + (u : ℂ) * Complex.I) - φ ((n : ℂ) - (u : ℂ) * Complex.I)
          - φ ((a : ℂ) + (u : ℂ) * Complex.I) + φ ((a : ℂ) - (u : ℂ) * Complex.I))
          / ((Real.exp (2 * Real.pi * u) : ℂ) - 1)) (Set.Ioi (0 : ℝ))) :
    ∑ k ∈ Finset.Icc a n, φ (k : ℂ)
      = (∫ u in (a : ℝ)..(n : ℝ), φ (u : ℂ)) + (φ (a : ℂ) + φ (n : ℂ)) / 2
        - Complex.I * ∫ u in Set.Ioi (0 : ℝ),
            (φ ((n : ℂ) + (u : ℂ) * Complex.I) - φ ((n : ℂ) - (u : ℂ) * Complex.I)
              - φ ((a : ℂ) + (u : ℂ) * Complex.I) + φ ((a : ℂ) - (u : ℂ) * Complex.I))
            / ((Real.exp (2 * Real.pi * u) : ℂ) - 1) :=
  RamanujanNotebooks.entry_13_17 φ a n han hφ hdecay hint
