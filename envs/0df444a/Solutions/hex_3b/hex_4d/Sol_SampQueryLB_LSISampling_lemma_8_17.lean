-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_17
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T13:01:14.291182+00:00
-- url     : https://prove2.me/submissions/c9359675-b86c-4517-ae11-a382cefcce1b

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

/-!
# Lemma 8.17 — Gaussian estimates

With `Φ̄(y) = ∫_y^∞ φ(s) ds`:

* (i) for `M ≥ 1`, `∫_0^M e^{y²/2} dy ≤ 2 e^{M²/2} / M`;
* (ii) for `t ≥ 4`, `y₋ ∈ [-t, t]`, `y₊ ≥ y₋` and `δ = (t² - y₋²)/2`,
  `Φ̄(y₊) (1 + δ + log (1/Φ̄(y₊))) ∫_{y₋}^{y₊} e^{y²/2} dy ≤ 20 e^{t²/2} / t`.

Ingredients: `∫_0^M e^{y²/2} dy ≤ 4 e^{M²/2} / (1 + |M|)` for every real `M`;
`Φ̄(y) e^{y²/2} ≤ 1/(1+y)` and `log (1/Φ̄(y)) ≤ y² + 3` for `y ≥ 0`; `v log(1/v) ≤ 1`;
and the splitting of the integral at `0`.
-/

open MeasureTheory
open scoped ContDiff

namespace SampQueryLB.LSISampling.GaussianEstimates

open SampQueryLB.LSISampling

/-! ## The integral of `e^{y²/2}` -/

theorem intervalIntegrable_exp_sq (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => Real.exp (y ^ 2 / 2)) volume a b :=
  Continuous.intervalIntegrable (by fun_prop) _ _

/-- Part (i), for every `M > 0`. -/
theorem integral_exp_sq_le {M : ℝ} (hM : 0 < M) :
    ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 2 * Real.exp (M ^ 2 / 2) / M := by
  have hc : Continuous fun y : ℝ => Real.exp (M / 2 * y) := by fun_prop
  have h1 : ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ ∫ y in (0 : ℝ)..M, Real.exp (M / 2 * y) := by
    refine intervalIntegral.integral_mono_on hM.le (intervalIntegrable_exp_sq 0 M)
      (hc.intervalIntegrable _ _) fun y hy => ?_
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have h2 : ∫ y in (0 : ℝ)..M, Real.exp (M / 2 * y) = (Real.exp (M ^ 2 / 2) - 1) / (M / 2) := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt (fun y : ℝ => Real.exp (M / 2 * y) / (M / 2)) (Real.exp (M / 2 * y)) y := by
      intro y _
      have h := ((hasDerivAt_id' y).const_mul (M / 2)).exp.div_const (M / 2)
      refine h.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    rw [mul_zero, Real.exp_zero, show M / 2 * M = M ^ 2 / 2 by ring]
    ring
  rw [h2] at h1
  have h3 : (Real.exp (M ^ 2 / 2) - 1) / (M / 2) ≤ 2 * Real.exp (M ^ 2 / 2) / M := by
    rw [div_le_div_iff₀ (by positivity) hM]
    nlinarith [Real.exp_pos (M ^ 2 / 2)]
  linarith

/-- The extended form of part (i): `∫_0^M e^{y²/2} dy ≤ 4 e^{M²/2} / (1 + |M|)` for every real `M`
(the integral is nonpositive for `M ≤ 0`). -/
theorem integral_exp_sq_le' (M : ℝ) :
    ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 4 * Real.exp (M ^ 2 / 2) / (1 + |M|) := by
  have he := Real.exp_pos (M ^ 2 / 2)
  rcases le_total M 0 with hM | hM
  · have h1 : ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      have := intervalIntegral.integral_nonneg (μ := volume) hM
        (fun y _ => (Real.exp_pos (y ^ 2 / 2)).le)
      linarith
    have h2 : 0 ≤ 4 * Real.exp (M ^ 2 / 2) / (1 + |M|) := by positivity
    linarith
  · rw [abs_of_nonneg hM]
    rcases le_total 1 M with h | h
    · have h1 := integral_exp_sq_le (lt_of_lt_of_le one_pos h)
      have h2 : 2 * Real.exp (M ^ 2 / 2) / M ≤ 4 * Real.exp (M ^ 2 / 2) / (1 + M) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      linarith
    · have h1 : ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤
          ∫ _y in (0 : ℝ)..M, Real.exp (M ^ 2 / 2) := by
        refine intervalIntegral.integral_mono_on hM (intervalIntegrable_exp_sq 0 M)
          (intervalIntegrable_const (μ := volume)) fun y hy => ?_
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hy.1, hy.2]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have h2 : M * Real.exp (M ^ 2 / 2) ≤ 4 * Real.exp (M ^ 2 / 2) / (1 + M) := by
        rw [le_div_iff₀ (by linarith)]
        have h3 : M * (1 + M) ≤ 4 := by nlinarith
        nlinarith
      linarith

/-! ## The Gaussian tail -/

theorem phi_pos (s : ℝ) : 0 < phi s :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

theorem phi_eq : phi = fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi) := by
  funext s
  unfold phi
  congr 2
  ring

theorem integrable_phi : Integrable phi := by
  rw [phi_eq]
  exact (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).div_const _

theorem integral_phi : ∫ s, phi s = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [phi_eq, integral_div, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact div_self h2.ne'

theorem two_le_sqrt_two_pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
  have h : (2 : ℝ) = Real.sqrt (2 ^ 2) := by
    rw [Real.sqrt_sq (by norm_num)]
  rw [h]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])

theorem sqrt_two_pi_le_three : Real.sqrt (2 * Real.pi) ≤ 3 := by
  have h : (3 : ℝ) = Real.sqrt (3 ^ 2) := by
    rw [Real.sqrt_sq (by norm_num)]
  rw [h]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_le_four])

/-- `Φ̄(y) ≤ 1`. -/
theorem tail_le_one (y : ℝ) : ∫ s in Set.Ioi y, phi s ≤ 1 := by
  rw [← integral_phi]
  exact setIntegral_le_integral integrable_phi (ae_of_all _ fun s => (phi_pos s).le)

/-- `Φ̄(y) ≥ φ(|y| + 1)`. -/
theorem le_tail (y : ℝ) : phi (|y| + 1) ≤ ∫ s in Set.Ioi y, phi s := by
  have h1 : ∫ s in Set.Ioc y (y + 1), phi s ≤ ∫ s in Set.Ioi y, phi s :=
    setIntegral_mono_set integrable_phi.integrableOn (ae_of_all _ fun s => (phi_pos s).le)
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  have hvol : (volume : Measure ℝ).real (Set.Ioc y (y + 1)) = 1 := by
    rw [measureReal_def, Real.volume_Ioc]
    simp
  have h2 : phi (|y| + 1) * (volume : Measure ℝ).real (Set.Ioc y (y + 1)) ≤
      ∫ s in Set.Ioc y (y + 1), phi s := by
    refine setIntegral_ge_of_const_le_real measurableSet_Ioc (by simp) (fun s hs => ?_)
      integrable_phi.integrableOn
    unfold phi
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have habs : |s| ≤ |y| + 1 := by
      rw [abs_le]
      constructor
      · have := neg_abs_le y
        linarith [hs.1]
      · have := le_abs_self y
        linarith [hs.2]
    have hsq : s ^ 2 ≤ (|y| + 1) ^ 2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg s) habs 2
    linarith
  rw [hvol, mul_one] at h2
  linarith

theorem tail_pos (y : ℝ) : 0 < ∫ s in Set.Ioi y, phi s :=
  lt_of_lt_of_le (phi_pos _) (le_tail y)

/-- The Gaussian tail with its decay: `Φ̄(y) e^{y²/2} ≤ 1/(1+y)` for `y ≥ 0`. -/
theorem tail_mul_exp_le {y : ℝ} (hy : 0 ≤ y) :
    (∫ s in Set.Ioi y, phi s) * Real.exp (y ^ 2 / 2) ≤ 1 / (1 + y) := by
  have ha : -(1 + y) < 0 := by linarith
  have hI := integrableOn_exp_mul_Ioi ha y
  have hval := integral_exp_mul_Ioi ha y
  have hpt : ∀ s ∈ Set.Ioi y, phi s ≤
      Real.exp (-y ^ 2 / 2 + 1 / 2 + (1 + y) * y) / Real.sqrt (2 * Real.pi) *
        Real.exp (-(1 + y) * s) := by
    intro s _
    unfold phi
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (s - y - 1)]
  have h1 : ∫ s in Set.Ioi y, phi s ≤
      ∫ s in Set.Ioi y, Real.exp (-y ^ 2 / 2 + 1 / 2 + (1 + y) * y) / Real.sqrt (2 * Real.pi) *
        Real.exp (-(1 + y) * s) :=
    setIntegral_mono_on integrable_phi.integrableOn (hI.const_mul _) measurableSet_Ioi hpt
  rw [integral_const_mul, hval] at h1
  have h2 : Real.exp (-y ^ 2 / 2 + 1 / 2 + (1 + y) * y) / Real.sqrt (2 * Real.pi) *
      (-Real.exp (-(1 + y) * y) / -(1 + y)) * Real.exp (y ^ 2 / 2) =
      Real.exp (1 / 2) / Real.sqrt (2 * Real.pi) / (1 + y) := by
    have e : Real.exp (-y ^ 2 / 2 + 1 / 2 + (1 + y) * y) * Real.exp (-(1 + y) * y) *
        Real.exp (y ^ 2 / 2) = Real.exp (1 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← e]
    field_simp
  have h3 : Real.exp (1 / 2) / Real.sqrt (2 * Real.pi) ≤ 1 := by
    have h4 : Real.exp (1 / 2) ≤ 2 := by
      have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h6 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact le_trans h4 two_le_sqrt_two_pi
  calc (∫ s in Set.Ioi y, phi s) * Real.exp (y ^ 2 / 2)
      ≤ Real.exp (-y ^ 2 / 2 + 1 / 2 + (1 + y) * y) / Real.sqrt (2 * Real.pi) *
          (-Real.exp (-(1 + y) * y) / -(1 + y)) * Real.exp (y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (1 / 2) / Real.sqrt (2 * Real.pi) / (1 + y) := h2
    _ ≤ 1 / (1 + y) := div_le_div_of_nonneg_right h3 (by linarith)

/-- `log (1 / Φ̄(y)) ≤ y² + 3` for `y ≥ 0`. -/
theorem log_inv_tail_le {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 / ∫ s in Set.Ioi y, phi s) ≤ y ^ 2 + 3 := by
  have h1 := le_tail y
  rw [abs_of_nonneg hy] at h1
  have hpos := phi_pos (y + 1)
  have h2 : Real.log (1 / ∫ s in Set.Ioi y, phi s) ≤ Real.log (1 / phi (y + 1)) :=
    Real.log_le_log (by have := tail_pos y; positivity)
      (one_div_le_one_div_of_le hpos h1)
  have hs := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)
  have h3 : Real.log (1 / phi (y + 1)) = (y + 1) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) := by
    unfold phi
    rw [one_div_div, Real.log_div hs.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h4 : Real.log (Real.sqrt (2 * Real.pi)) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos hs
    have := sqrt_two_pi_le_three
    linarith
  rw [h3] at h2
  nlinarith [sq_nonneg (y - 1)]

/-- `v log(1/v) ≤ 1` for `0 < v`. -/
theorem mul_log_inv_le {v : ℝ} (hv : 0 < v) : v * Real.log (1 / v) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / v)
  have h2 : v * Real.log (1 / v) ≤ v * (1 / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have h3 : v * (1 / v - 1) = 1 - v := by
    field_simp
  linarith

/-! ## Part (ii) -/

/-- `t³ ≤ e^{t²/2}` for `t ≥ 4`. -/
theorem cube_le_exp {t : ℝ} (ht : 4 ≤ t) : t ^ 3 ≤ Real.exp (t ^ 2 / 2) := by
  have h1 : 1 + t ^ 2 / 4 + (t ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 4) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have h2 : Real.exp (t ^ 2 / 2) = Real.exp (t ^ 2 / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : t ^ 4 / 32 ≤ Real.exp (t ^ 2 / 4) := by nlinarith [sq_nonneg t]
  have h4 : (t ^ 4 / 32) ^ 2 ≤ Real.exp (t ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (1024 : ℝ) ≤ t ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 5
    norm_num at h
    exact h
  have h6 : (0 : ℝ) ≤ t ^ 3 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  rw [h2]
  nlinarith

theorem sq_le_exp_div {t : ℝ} (ht : 4 ≤ t) : t ^ 2 ≤ Real.exp (t ^ 2 / 2) / t := by
  rw [le_div_iff₀ (by linarith)]
  have := cube_le_exp ht
  nlinarith

/-- `(2 + δ) e^{-δ} ≤ 2` for `δ ≥ 0`. -/
theorem decay_small {δ : ℝ} (hδ : 0 ≤ δ) : (2 + δ) * Real.exp (-δ) ≤ 2 := by
  have h2 : δ + 1 ≤ Real.exp δ := Real.add_one_le_exp δ
  have h3 : Real.exp (-δ) * Real.exp δ = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-δ)).le
  nlinarith

/-- `(2 + δ) e^{-δ} t ≤ 4` for `δ ≥ t²/4`, `t > 0`. -/
theorem decay_large {t δ : ℝ} (ht0 : 0 < t) (h : t ^ 2 / 4 ≤ δ) :
    (2 + δ) * Real.exp (-δ) * t ≤ 4 := by
  have hx0 := Real.exp_pos (-δ / 2)
  have hx2 : Real.exp (-δ) = Real.exp (-δ / 2) * Real.exp (-δ / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx1 : (1 + δ / 2) * Real.exp (-δ / 2) ≤ 1 := by
    have h2 : δ / 2 + 1 ≤ Real.exp (δ / 2) := Real.add_one_le_exp (δ / 2)
    have h3 : Real.exp (δ / 2) * Real.exp (-δ / 2) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    have h5 := mul_le_mul_of_nonneg_right h2 hx0.le
    linarith
  have hz : Real.exp (-δ / 2) ≤ Real.exp (-(t ^ 2 / 8)) := Real.exp_le_exp.mpr (by linarith)
  have hzt : Real.exp (-(t ^ 2 / 8)) * t ≤ 2 := by
    have h2 : t ^ 2 / 8 + 1 ≤ Real.exp (t ^ 2 / 8) := Real.add_one_le_exp (t ^ 2 / 8)
    have h3 : Real.exp (-(t ^ 2 / 8)) * Real.exp (t ^ 2 / 8) = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 : t / 2 ≤ Real.exp (t ^ 2 / 8) := by nlinarith [sq_nonneg (t - 2)]
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(t ^ 2 / 8))).le
    linarith
  have h7 : Real.exp (-δ / 2) * t ≤ 2 := le_trans (mul_le_mul_of_nonneg_right hz ht0.le) hzt
  have h8 : 0 ≤ Real.exp (-δ / 2) * t := mul_nonneg hx0.le ht0.le
  have h9 := mul_le_mul_of_nonneg_right hx1 h8
  rw [hx2]
  nlinarith

/-- `(2 + δ) e^{-δ} / (1 + m) ≤ 4 / t` when `m ≥ 0`, `m² = t² - 2δ`, `δ ≥ 0` and `t ≥ 4`. -/
theorem decay_bound {t δ m : ℝ} (ht : 4 ≤ t) (hδ : 0 ≤ δ) (hm : 0 ≤ m)
    (hmδ : m ^ 2 = t ^ 2 - 2 * δ) : (2 + δ) * Real.exp (-δ) / (1 + m) ≤ 4 / t := by
  have ht0 : 0 < t := by linarith
  rw [div_le_div_iff₀ (by linarith) ht0]
  rcases le_total δ (t ^ 2 / 4) with h | h
  · have hm2 : t / 2 ≤ m := by
      by_contra hc
      have hc' : m < t / 2 := not_le.mp hc
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right (decay_small hδ) ht0.le
    nlinarith
  · have h6 := decay_large ht0 h
    nlinarith

theorem integral_exp_sq_nonpos {M : ℝ} (hM : M ≤ 0) :
    ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 0 := by
  rw [intervalIntegral.integral_symm]
  have := intervalIntegral.integral_nonneg (μ := volume) hM
    (fun y _ => (Real.exp_pos (y ^ 2 / 2)).le)
  linarith

/-- The integral of the even function `e^{y²/2}` over `[y₋, y₊]`, split at `0`. -/
theorem integral_split (ym yp : ℝ) : ∫ y in ym..yp, Real.exp (y ^ 2 / 2) =
    (∫ y in (0 : ℝ)..(-ym), Real.exp (y ^ 2 / 2)) + ∫ y in (0 : ℝ)..yp, Real.exp (y ^ 2 / 2) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_sq ym 0) (intervalIntegrable_exp_sq 0 yp)
  have h2 : ∫ y in (0 : ℝ)..(-ym), Real.exp (y ^ 2 / 2) =
      ∫ y in ym..(0 : ℝ), Real.exp (y ^ 2 / 2) := by
    have h3 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -ym)
      (fun y : ℝ => Real.exp (y ^ 2 / 2))
    simp only [neg_neg, neg_zero, neg_sq] at h3
    exact h3
  rw [h2, h1]

/-- The contribution of the negative half-line: `P` stands for `Φ̄(y₊)` and `E` for the
entropy factor. -/
theorem neg_part {t ym P E δ : ℝ} (ht : 4 ≤ t) (hδ0 : 0 ≤ δ)
    (hδm : (-ym) ^ 2 = t ^ 2 - 2 * δ) (hPEnn : 0 ≤ P * E) (hPE : P * E ≤ 2 + δ) :
    P * E * (∫ y in (0 : ℝ)..(-ym), Real.exp (y ^ 2 / 2)) ≤ 16 * (Real.exp (t ^ 2 / 2) / t) := by
  have ht0 : 0 < t := by linarith
  have hJ := integral_exp_sq_le' (-ym)
  have hexp : Real.exp ((-ym) ^ 2 / 2) = Real.exp (t ^ 2 / 2) * Real.exp (-δ) := by
    rw [← Real.exp_add, hδm]
    congr 1
    ring
  have hdec := decay_bound ht hδ0 (abs_nonneg (-ym)) (by rw [sq_abs, hδm])
  calc P * E * (∫ y in (0 : ℝ)..(-ym), Real.exp (y ^ 2 / 2))
      ≤ P * E * (4 * Real.exp ((-ym) ^ 2 / 2) / (1 + |-ym|)) :=
        mul_le_mul_of_nonneg_left hJ hPEnn
    _ ≤ (2 + δ) * (4 * Real.exp ((-ym) ^ 2 / 2) / (1 + |-ym|)) :=
        mul_le_mul_of_nonneg_right hPE (by positivity)
    _ = 4 * Real.exp (t ^ 2 / 2) * ((2 + δ) * Real.exp (-δ) / (1 + |-ym|)) := by
        rw [hexp]
        ring
    _ ≤ 4 * Real.exp (t ^ 2 / 2) * (4 / t) := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = 16 * (Real.exp (t ^ 2 / 2) / t) := by ring

/-- The algebra behind the contribution of the positive half-line: `P E J ≤ 4 (5 + δ)` when
`P a ≤ w`, `J ≤ 4 a w`, `E ≤ y² + 4 + δ` and `w = 1/(1+y)`. -/
theorem pos_part_alg {P E J a w y δ : ℝ} (hP0 : 0 ≤ P) (hE0 : 0 ≤ E) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hy : 0 ≤ y) (hwy : w * y ≤ 1) (hδ0 : 0 ≤ δ) (hJ : J ≤ 4 * a * w) (hPa : P * a ≤ w)
    (hE : E ≤ y ^ 2 + 4 + δ) : P * E * J ≤ 4 * (5 + δ) := by
  have h1 : P * E * J ≤ P * E * (4 * a * w) := mul_le_mul_of_nonneg_left hJ (mul_nonneg hP0 hE0)
  have h2 : P * E * (4 * a * w) = 4 * w * E * (P * a) := by ring
  have h3 : 4 * w * E * (P * a) ≤ 4 * w * E * w :=
    mul_le_mul_of_nonneg_left hPa (mul_nonneg (by positivity) hE0)
  have h4 : 4 * w * E * w ≤ 4 * w * (y ^ 2 + 4 + δ) * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hw0.le
  have hwy0 : 0 ≤ w * y := mul_nonneg hw0.le hy
  have hwy2 : (w * y) ^ 2 ≤ 1 := by nlinarith
  have hw2 : w ^ 2 ≤ 1 := by nlinarith
  have hw3 : w ^ 2 * (4 + δ) ≤ 1 * (4 + δ) := mul_le_mul_of_nonneg_right hw2 (by linarith)
  have h5 : 4 * w * (y ^ 2 + 4 + δ) * w = 4 * ((w * y) ^ 2 + w ^ 2 * (4 + δ)) := by ring
  linarith

theorem log_inv_tail_nonneg (y : ℝ) : 0 ≤ Real.log (1 / ∫ s in Set.Ioi y, phi s) := by
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (tail_pos y)]
  linarith [tail_le_one y]

/-- The contribution of the positive half-line. -/
theorem pos_part {t δ : ℝ} (yp : ℝ) (ht : 4 ≤ t) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ t ^ 2 / 2) :
    (∫ s in Set.Ioi yp, phi s) * (1 + δ + Real.log (1 / ∫ s in Set.Ioi yp, phi s)) *
      (∫ y in (0 : ℝ)..yp, Real.exp (y ^ 2 / 2)) ≤ 4 * (Real.exp (t ^ 2 / 2) / t) := by
  have ht0 : 0 < t := by linarith
  have hP0 := tail_pos yp
  have hL0 := log_inv_tail_nonneg yp
  have hE0 : 0 ≤ 1 + δ + Real.log (1 / ∫ s in Set.Ioi yp, phi s) := by linarith
  rcases le_total yp 0 with hy | hy
  · have hJ := integral_exp_sq_nonpos hy
    have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP0.le hE0) hJ
    have h2 : 0 ≤ 4 * (Real.exp (t ^ 2 / 2) / t) := by positivity
    linarith
  · have hJ := integral_exp_sq_le' yp
    rw [abs_of_nonneg hy] at hJ
    have hw0 : 0 < 1 / (1 + yp) := by positivity
    have hw1 : 1 / (1 + yp) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hwy : 1 / (1 + yp) * yp ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by linarith)]
      linarith
    have hJ' : ∫ y in (0 : ℝ)..yp, Real.exp (y ^ 2 / 2) ≤
        4 * Real.exp (yp ^ 2 / 2) * (1 / (1 + yp)) := by
      calc ∫ y in (0 : ℝ)..yp, Real.exp (y ^ 2 / 2) ≤ 4 * Real.exp (yp ^ 2 / 2) / (1 + yp) := hJ
        _ = 4 * Real.exp (yp ^ 2 / 2) * (1 / (1 + yp)) := by ring
    have hE : 1 + δ + Real.log (1 / ∫ s in Set.Ioi yp, phi s) ≤ yp ^ 2 + 4 + δ := by
      have := log_inv_tail_le hy
      linarith
    have h := pos_part_alg hP0.le hE0 hw0 hw1 hy hwy hδ0 hJ' (tail_mul_exp_le hy) hE
    have h6 : 4 * (5 + δ) ≤ 4 * t ^ 2 := by nlinarith
    have h7 := sq_le_exp_div ht
    linarith

/-- Part (ii) with the constant `20`. -/
theorem main_bound {t ym : ℝ} (yp : ℝ) (ht : 4 ≤ t) (hm1 : -t ≤ ym) (hm2 : ym ≤ t) :
    (∫ s in Set.Ioi yp, phi s) *
        (1 + (t ^ 2 - ym ^ 2) / 2 + Real.log (1 / ∫ s in Set.Ioi yp, phi s)) *
        (∫ y in ym..yp, Real.exp (y ^ 2 / 2)) ≤ 20 * (Real.exp (t ^ 2 / 2) / t) := by
  have hδ0 : 0 ≤ (t ^ 2 - ym ^ 2) / 2 := by nlinarith
  have hδ1 : (t ^ 2 - ym ^ 2) / 2 ≤ t ^ 2 / 2 := by nlinarith [sq_nonneg ym]
  have hδm : (-ym) ^ 2 = t ^ 2 - 2 * ((t ^ 2 - ym ^ 2) / 2) := by ring
  have hP0 := tail_pos yp
  have hP1 := tail_le_one yp
  have hL0 := log_inv_tail_nonneg yp
  have hPL := mul_log_inv_le hP0
  have hE0 : 0 ≤ 1 + (t ^ 2 - ym ^ 2) / 2 + Real.log (1 / ∫ s in Set.Ioi yp, phi s) := by linarith
  have h3 : (∫ s in Set.Ioi yp, phi s) * (1 + (t ^ 2 - ym ^ 2) / 2) ≤
      1 * (1 + (t ^ 2 - ym ^ 2) / 2) := mul_le_mul_of_nonneg_right hP1 (by linarith)
  have hPE : (∫ s in Set.Ioi yp, phi s) *
      (1 + (t ^ 2 - ym ^ 2) / 2 + Real.log (1 / ∫ s in Set.Ioi yp, phi s)) ≤
      2 + (t ^ 2 - ym ^ 2) / 2 := by
    rw [mul_add]
    linarith
  have h1 := neg_part ht hδ0 hδm (mul_nonneg hP0.le hE0) hPE
  have h2 := pos_part yp ht hδ0 hδ1
  rw [integral_split, mul_add]
  linarith

end SampQueryLB.LSISampling.GaussianEstimates

open SampQueryLB.LSISampling SampQueryLB.LSISampling.GaussianEstimates

theorem solution :
    (∀ M : ℝ, 1 ≤ M →
      ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 2 * Real.exp (M ^ 2 / 2) / M) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t → ∀ ym : ℝ, -t ≤ ym → ym ≤ t → ∀ yp : ℝ, ym ≤ yp →
      (∫ s in Set.Ioi yp, phi s) *
          (1 + (t ^ 2 - ym ^ 2) / 2 + Real.log (1 / ∫ s in Set.Ioi yp, phi s)) *
          (∫ y in ym..yp, Real.exp (y ^ 2 / 2)) ≤
        C * (Real.exp (t ^ 2 / 2) / t) :=
  ⟨fun M hM => integral_exp_sq_le (lt_of_lt_of_le one_pos hM), 20, by norm_num,
    fun _ ht _ hm1 hm2 yp _ => main_bound yp ht hm1 hm2⟩
