-- Prove2me | solution 5 for CoadjointFlagSync.mul_pair_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:37:14.722422+00:00
-- url     : https://prove2.me/submissions/9e4265e9-4103-4caf-8ad8-25f7091b5378

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (p q : Int) : (p * q) * (p * q) = (p * p) * (q * q) := by
  ring
