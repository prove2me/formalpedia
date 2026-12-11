-- Prove2me | solution 1 for YM185.nat_add_right_cancel_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:47:39.28583+00:00
-- url     : https://prove2.me/submissions/d7c25ada-2eb2-426e-a8b6-3d3a8ae38c13

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem solution (a b c : Nat) (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact Eq.trans (Nat.add_zero a).symm (Eq.trans h (Nat.add_zero b))
  | succ k ih => exact ih (Nat.succ.inj h)
