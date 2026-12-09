-- Prove2me | solution 1 for Helfgott.integrable_exp_neg_abs_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T11:00:21.838296+00:00
-- url     : https://prove2.me/submissions/5466459c-3360-4d07-9042-b9c04c2c371a

import Mathlib
open Complex MeasureTheory Set Filter Real
open scoped Real

theorem solution {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-(c * |t|))) := by
  set K := max 1 (2 / c ^ 2) with hK
  refine (integrable_inv_one_add_sq.const_mul K).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg t))
  have h2 : 1 + c ^ 2 * t ^ 2 / 2 ≤ Real.exp (c * |t|) := by
    have : (c * |t|) ^ 2 = c ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [mul_nonneg hc.le (abs_nonneg t)]
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 / c ^ 2 ≤ K := le_max_right _ _
  have h3 : 1 + t ^ 2 ≤ K * (1 + c ^ 2 * t ^ 2 / 2) := by
    have : t ^ 2 ≤ K * (c ^ 2 * t ^ 2 / 2) := by
      have hc2 : 0 < c ^ 2 := by positivity
      calc t ^ 2 = (2 / c ^ 2) * (c ^ 2 * t ^ 2 / 2) := by field_simp
        _ ≤ K * (c ^ 2 * t ^ 2 / 2) := mul_le_mul_of_nonneg_right hK2 (by positivity)
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  nlinarith [Real.exp_pos (c * |t|)]
