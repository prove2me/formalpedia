-- Prove2me | solution 1 for CovariantQECGeometry.int_mul_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:52:10.839273+00:00
-- url     : https://prove2.me/submissions/92fc0f7e-11f1-4af2-ab30-0a8b2960b060

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (M a b : Int) (ha1 : -M ≤ a) (ha2 : a ≤ M) :
    -(M * intAbs b) ≤ a * b ∧ a * b ≤ M * intAbs b := by
  unfold intAbs
  split_ifs with h
  · constructor <;> nlinarith
  · constructor <;> nlinarith
