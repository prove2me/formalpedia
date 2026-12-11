-- Prove2me | solution 2 for CoadjointFlagSync.kahler_polar_scalar_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:25:44.546011+00:00
-- url     : https://prove2.me/submissions/3a1375a2-a8f4-470b-b359-2e08d4947bcc

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (ap1 am1 ap2 am2 : Int) :
    2 * (-(ap1 - am1) * (ap2 - am2) + (ap1 + am1) * (ap2 + am2))
      = 4 * (ap1 * am2 + am1 * ap2) := by
  ring
