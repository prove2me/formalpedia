-- Prove2me | solution 1 for Noba2021.Bridges.sineCompensatedBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:46:12.067131+00:00
-- url     : https://prove2.me/submissions/807e97d5-3a46-4f64-b6ec-0a85a02c15a9

import Mathlib
set_option autoImplicit false

theorem solution (z : ℝ) (hz : |z| ≤ 1) : |Real.sin z - z| ≤ z^2/6 := by
  have hp (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) : |Real.sin x - x| ≤ x^2/6 := by
    have hh := Real.sin_le hx
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    have h := Real.sin_ge_sub_cube hx
    have hpow : x^3 ≤ x^2 := by
      calc
        x^3 = x * x^2 := by ring
        _ ≤ 1 * x^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
        _ = _ := one_mul _
    linarith
  rcases le_or_gt 0 z with h | h
  · exact hp z h (by simpa [abs_of_nonneg h] using hz)
  · have hh := hp (-z) (neg_nonneg.mpr h.le) (by simpa [abs_of_neg h] using hz)
    have he : Real.sin (-z) - (-z) = -(Real.sin z-z) := by rw [Real.sin_neg]; ring
    rw [he,abs_neg,neg_sq] at hh
    exact hh
