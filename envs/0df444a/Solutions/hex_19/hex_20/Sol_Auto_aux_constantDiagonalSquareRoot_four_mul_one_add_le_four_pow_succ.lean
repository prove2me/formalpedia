-- Prove2me | solution 1 for Auto.aux_constantDiagonalSquareRoot_four_mul_one_add_le_four_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T11:35:23.208135+00:00
-- url     : https://prove2.me/submissions/7f8d529c-36a5-4df1-b86a-8ab1edad3c57

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (N : ℕ) :
    4 * ((N + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (N + 1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    change 4 * ((n + 1 + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (n + 1 + 1)
    rw [pow_succ]
    simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
