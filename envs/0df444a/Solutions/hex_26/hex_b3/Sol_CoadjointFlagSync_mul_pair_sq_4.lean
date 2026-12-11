-- Prove2me | solution 4 for CoadjointFlagSync.mul_pair_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:51:15.432913+00:00
-- url     : https://prove2.me/submissions/aaa50136-110a-4337-8883-02131c28cec6

import Mathlib.Tactic
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (p q : Int) : (p * q) * (p * q) = (p * p) * (q * q) := by ring
