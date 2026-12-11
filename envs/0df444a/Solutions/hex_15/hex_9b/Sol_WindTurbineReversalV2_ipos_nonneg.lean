-- Prove2me | solution 1 for WindTurbineReversalV2.ipos_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:04:11.028306+00:00
-- url     : https://prove2.me/submissions/b3cde567-0224-4dc0-af28-354d18489ecd

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (x : Int) : 0 ≤ ipos x := by
  dsimp only [ipos]; split <;> omega
