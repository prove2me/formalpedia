-- Prove2me | solution 2 for CovariantQECGeometry.int_mul_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:51:40.222458+00:00
-- url     : https://prove2.me/submissions/2cdeb44e-5a03-4d90-9180-e886b66be6de

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (x : Int) : 0 ≤ x * x := mul_self_nonneg x
