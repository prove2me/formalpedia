-- Prove2me | solution 3 for CoadjointFlagSync.cs_weighted_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:48:28.673822+00:00
-- url     : https://prove2.me/submissions/bd9b0763-b821-49ea-8465-826eecd988a2

import Mathlib.Tactic
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (D1 D2 x1 x2 : Int) :
    (D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2)) - (D1 * x1 + D2 * x2) * (D1 * x1 + D2 * x2)
      = D1 * D2 * ((x1 - x2) * (x1 - x2)) := by ring
