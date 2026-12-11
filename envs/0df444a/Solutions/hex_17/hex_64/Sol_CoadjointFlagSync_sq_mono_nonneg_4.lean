-- Prove2me | solution 4 for CoadjointFlagSync.sq_mono_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:14:17.793602+00:00
-- url     : https://prove2.me/submissions/8bd5b63f-c533-43f7-bc91-f13864b04e27

import Mathlib.Tactic
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by nlinarith
