-- Prove2me | solution 1 for CoadjointFlagSync.mul_pair_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:06:27.151113+00:00
-- url     : https://prove2.me/submissions/8d9cc4fd-a3c2-48a8-902d-6a4d73473802

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (p q : Int) : (p * q) * (p * q) = (p * p) * (q * q) := by ring
