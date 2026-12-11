-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.cross_block_pointwise_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:05:15.471364+00:00
-- url     : https://prove2.me/submissions/ef515bc5-a934-4d36-ae02-9c7908a648f5

import Mathlib
theorem solution (D q p x : Int)
    (hD : 0 < D) (hq0 : 0 < q) (hq : 2 * q <= D) (hp0 : 0 <= p) (hp : 4 * p <= D) :
    D * q * (max (p - q + 2 * x) 0 - max (p - q) 0 - min q p) + 2 * q * q * p <=
      2 * D * (x * x) := by
  have h1 : 0 ≤ D * (2 * x - q) ^ 2 := mul_nonneg hD.le (sq_nonneg _)
  have h2 : 0 ≤ q ^ 2 * (D - 4 * p) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ q * p * (D - 2 * q) := mul_nonneg (mul_nonneg hq0.le hp0) (by linarith)
  have h4 : 0 ≤ D * (x * x) := mul_nonneg hD.le (mul_self_nonneg x)
  rcases le_total q p with h | h <;> rcases le_total 0 (p - q + 2 * x) with k | k
  · rw [min_eq_left h, max_eq_left k, max_eq_left (by linarith)]; nlinarith
  · rw [min_eq_left h, max_eq_right k, max_eq_left (by linarith)]; nlinarith
  · rw [min_eq_right h, max_eq_left k, max_eq_right (by linarith)]; nlinarith
  · rw [min_eq_right h, max_eq_right k, max_eq_right (by linarith)]; nlinarith
