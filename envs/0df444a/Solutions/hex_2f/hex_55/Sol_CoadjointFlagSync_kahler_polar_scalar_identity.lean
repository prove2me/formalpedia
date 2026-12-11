-- Prove2me | solution 1 for CoadjointFlagSync.kahler_polar_scalar_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:06:10.893638+00:00
-- url     : https://prove2.me/submissions/b4456f04-220c-49af-bee9-30dd380c2780

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (ap1 am1 ap2 am2 : Int) :
    2 * (-(ap1 - am1) * (ap2 - am2) + (ap1 + am1) * (ap2 + am2))
      = 4 * (ap1 * am2 + am1 * ap2) := by ring
