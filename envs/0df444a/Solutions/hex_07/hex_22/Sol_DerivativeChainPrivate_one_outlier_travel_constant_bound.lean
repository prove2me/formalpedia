-- Prove2me | solution 1 for DerivativeChainPrivate.one_outlier_travel_constant_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-29T04:10:45.809769+00:00
-- url     : https://prove2.me/submissions/2cf4c05c-3152-4cff-8dbe-3718a1a7deb4

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution (n : ℕ) (hn : 2 ≤ n) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : n ≤ 6 ∨ K ≤ (6 : ℝ) / 11) :
    min (Real.sqrt ((n : ℝ) - 1)) (2 * Real.sqrt (1 + K ^ 2)) ≤
      2 * Real.sqrt 157 / 11 := by
  have hsq157 : (Real.sqrt 157) ^ 2 = 157 := Real.sq_sqrt (by norm_num)
  have hrhs_pos : (0 : ℝ) < 2 * Real.sqrt 157 / 11 := by positivity
  rcases hK with hn6 | hK6
  · apply min_le_of_left_le
    have hn5 : (n : ℝ) - 1 ≤ 5 := by
      have : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
      linarith
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : (Real.sqrt ((n : ℝ) - 1)) ^ 2 ≤ (2 * Real.sqrt 157 / 11) ^ 2 := by
      rw [Real.sq_sqrt hn1, div_pow, mul_pow, hsq157]
      linarith
    have hlhs_nn : 0 ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_nonneg _
    nlinarith
  · apply min_le_of_right_le
    have hsq : (2 * Real.sqrt (1 + K ^ 2)) ^ 2 ≤ (2 * Real.sqrt 157 / 11) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, hsq157]
      nlinarith
    have hlhs_nn : 0 ≤ 2 * Real.sqrt (1 + K ^ 2) := by positivity
    nlinarith

