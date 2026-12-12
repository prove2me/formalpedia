-- Prove2me | solution 1 for RleRelaxationV3.int_mul3_cross23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:25.87671+00:00
-- url     : https://prove2.me/submissions/486dee7e-1c93-4c30-b1a6-8c2c511a1038

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a2 a3 d1 d2 d3 : Int) : (a2 * d1 * d3) * (a3 * d1 * d2) = a2 * a3 * d2 * d3 * (d1 * d1) := by ring
