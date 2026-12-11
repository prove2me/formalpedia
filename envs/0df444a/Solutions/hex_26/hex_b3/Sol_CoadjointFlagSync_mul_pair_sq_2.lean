-- Prove2me | solution 2 for CoadjointFlagSync.mul_pair_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:19:00.566485+00:00
-- url     : https://prove2.me/submissions/7821318c-a4d7-4150-9b5b-b8960c38029b

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (p q : Int) : (p * q) * (p * q) = (p * p) * (q * q) := by ring
