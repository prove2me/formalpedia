-- Prove2me | solution 1 for PositivityTheory.jumpWindows.FourierIntegralBound.one_add_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:56:52.770872+00:00
-- url     : https://prove2.me/submissions/d90fdd4a-08d9-4f4d-9548-7006f1ae9c3f

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real

set_option autoImplicit false

theorem solution (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  have h2 : (0 : ℝ) ≤ 2 ^ N := pow_nonneg (by norm_num) N
  by_cases ht1 : t ≤ 1
  · calc
      (1 + t) ^ N ≤ 2 ^ N := by
        exact pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith : 1 + t ≤ 2) N
      _ = 2 ^ N * 1 := by
        rw [mul_one]
      _ ≤ 2 ^ N * (1 + t ^ N) := by
        apply mul_le_mul_of_nonneg_left ?_ h2
        linarith [pow_nonneg ht N]
  · rw [not_le] at ht1
    calc
      (1 + t) ^ N ≤ (2 * t) ^ N := by
        exact pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith : 1 + t ≤ 2 * t) N
      _ = 2 ^ N * t ^ N := by
        rw [mul_pow]
      _ ≤ 2 ^ N * (1 + t ^ N) := by
        apply mul_le_mul_of_nonneg_left ?_ h2
        linarith [pow_nonneg ht N]
