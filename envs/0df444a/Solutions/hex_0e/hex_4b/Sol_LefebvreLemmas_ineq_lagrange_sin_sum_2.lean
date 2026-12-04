-- Prove2me | solution 2 for LefebvreLemmas.ineq_lagrange_sin_sum
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:17.363649+00:00
-- url     : https://prove2.me/submissions/5ed44b0d-b2f6-4ec7-9df2-6c4e629c25a0

import Mathlib

set_option autoImplicit false

theorem solution (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.Icc 1 n, Real.sin (k * x) =
      Real.cos (x / 2) - Real.cos ((n + 1 / 2) * x) := by
  induction n with
  | zero =>
    have e : ((0 : ℕ) + 1 / 2 : ℝ) * x = x / 2 := by push_cast; ring
    rw [e]
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have h1 : ((m + 1 : ℕ) + 1 / 2 : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x + x / 2 := by ring
    have h2 : ((m : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x - x / 2 := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
