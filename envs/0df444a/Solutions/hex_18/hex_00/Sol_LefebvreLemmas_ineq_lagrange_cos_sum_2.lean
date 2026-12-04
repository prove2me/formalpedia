-- Prove2me | solution 2 for LefebvreLemmas.ineq_lagrange_cos_sum
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:15.252486+00:00
-- url     : https://prove2.me/submissions/d76d2586-42a0-4078-9c06-10306fb84bed

import Mathlib

set_option autoImplicit false

theorem solution (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.Icc 1 n, Real.cos (k * x) =
      Real.sin ((n + 1 / 2) * x) - Real.sin (x / 2) := by
  induction n with
  | zero =>
    have e : ((0 : ℕ) + 1 / 2 : ℝ) * x = x / 2 := by push_cast; ring
    rw [e]
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have h1 : ((m + 1 : ℕ) + 1 / 2 : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x + x / 2 := by ring
    have h2 : ((m : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x - x / 2 := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
