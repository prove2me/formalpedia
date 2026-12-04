-- Prove2me | solution 2 for LefebvreLemmas.ineq_sum_inv_three_consecutive
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:27.196994+00:00
-- url     : https://prove2.me/submissions/c24a4130-9681-455f-bff9-fa4556511652

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / 4 - 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring
