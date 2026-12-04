-- Prove2me | solution 1 for LefebvreLemmas.ineq_sum_inv_three_consecutive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:38:49.12586+00:00
-- url     : https://prove2.me/submissions/804acd4f-d832-471f-b842-c4150efeadef

import Mathlib
set_option autoImplicit false
theorem solution (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / 4 - 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  induction n with
  | zero => norm_num [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    field_simp <;> ring
