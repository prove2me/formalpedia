-- Prove2me | solution 2 for WindTurbineReversalV2.mul_nonpos_antitone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:05:31.311622+00:00
-- url     : https://prove2.me/submissions/19b27cb7-80a9-4dc3-8ed8-2f7c8d5773a9

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution {c a b : Int} (hc : c ≤ 0) (hab : a ≤ b) :
    c * b ≤ c * a := by
  have h1 : 0 ≤ -c := by omega
  have h2 := Int.mul_le_mul_of_nonneg_left hab h1
  have heq1 : (-c) * a = -(c * a) := by grind
  have heq2 : (-c) * b = -(c * b) := by grind
  omega
