-- Prove2me | solution 1 for RleRelaxationV3.int_eq_of_sq_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:22.335958+00:00
-- url     : https://prove2.me/submissions/29437f49-603a-4b9f-ac84-9e9ef660760a

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a b : Int) (h : (a - b) * (a - b) = 0) : a = b := by
  have := mul_self_eq_zero.mp h
  omega
