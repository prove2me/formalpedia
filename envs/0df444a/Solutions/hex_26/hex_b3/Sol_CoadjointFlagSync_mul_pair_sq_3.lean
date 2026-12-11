-- Prove2me | solution 3 for CoadjointFlagSync.mul_pair_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:24:38.288704+00:00
-- url     : https://prove2.me/submissions/5b7eed5e-2dd8-405f-bba7-1b4e46c7c1c4

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (p q : Int) : (p * q) * (p * q) = (p * p) * (q * q) := by
  ring
