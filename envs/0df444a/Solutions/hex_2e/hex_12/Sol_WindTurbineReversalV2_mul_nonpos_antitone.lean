-- Prove2me | solution 1 for WindTurbineReversalV2.mul_nonpos_antitone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:05:09.570939+00:00
-- url     : https://prove2.me/submissions/163a07f7-d4a1-4a6a-a89e-5aa3b19b95ca

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution {c a b : Int} (hc : c ≤ 0) (hab : a ≤ b) :
    c * b ≤ c * a := by
  have := Int.mul_le_mul_of_nonpos_left hc hab
  exact this
