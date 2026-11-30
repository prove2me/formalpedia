-- Prove2me | solution 1 for PositivityTheory.RgUd.UOrder.sum_range_mul_two_u
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T09:12:55.636685+00:00
-- url     : https://prove2.me/submissions/0ef396f2-a0a3-40d6-9dbe-9169735c77a6

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution (l : ℕ) : (∑ i ∈ Finset.range l, (i : ℝ)) * 2 = l * ((l : ℝ) - 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_succ]
    ring
