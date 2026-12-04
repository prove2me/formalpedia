-- Prove2me | solution 1 for LefebvreLemmas.ineq_bernoulli_second_order
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:19.035638+00:00
-- url     : https://prove2.me/submissions/bb873897-bb6d-4dac-929f-ec2d9f9f6dba

import Mathlib

set_option autoImplicit false

theorem solution (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 + n * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hmm : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith
    have h1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + x by linarith)
    rw [pow_succ (1 + x) m]
    push_cast
    nlinarith [mul_nonneg hmm (pow_nonneg hx 3)]
