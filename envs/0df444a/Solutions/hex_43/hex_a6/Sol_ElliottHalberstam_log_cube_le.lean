-- Prove2me | solution 1 for ElliottHalberstam.log_cube_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:06:27.869468+00:00
-- url     : https://prove2.me/submissions/6814ce0d-5ec2-458a-a44c-5b5d2f88f9ab

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {x : ℝ} (hx : 0 ≤ x) : Real.log x ^ 3 ≤ 27 * x := by
  rcases lt_or_ge x 1 with h | h
  · rcases eq_or_lt_of_le hx with rfl | hx0
    · simp
    have : Real.log x ≤ 0 := Real.log_nonpos hx h.le
    nlinarith [pow_two_nonneg (Real.log x)]
  have hL : 0 ≤ Real.log x := Real.log_nonneg h
  have h1 := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 3)
  have h2 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h3 : Real.log x ≤ 3 * x ^ ((1 : ℝ) / 3) := by
    rw [div_div_eq_mul_div, div_one] at h1; linarith
  calc Real.log x ^ 3 ≤ (3 * x ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hL h3 3
    _ = 27 * x := by rw [mul_pow, h2]; norm_num
