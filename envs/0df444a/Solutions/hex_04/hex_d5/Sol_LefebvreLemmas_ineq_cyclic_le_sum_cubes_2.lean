-- Prove2me | solution 2 for LefebvreLemmas.ineq_cyclic_le_sum_cubes
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:48.250792+00:00
-- url     : https://prove2.me/submissions/052398bd-5df1-4fed-ab5e-556fdd0c5421

import Mathlib

set_option autoImplicit false

theorem solution (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha) hb) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc) ha) (sq_nonneg (c - a)),
    mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg hb (sq_nonneg (b - c)),
    mul_nonneg hc (sq_nonneg (c - a))]
