-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_056
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.754764+00:00
-- url     : https://prove2.me/submissions/07db875f-3bf3-4b7d-a71e-5096855564d3

import Definitions.hex_3c.hex_0f.Def_RealPinwheel_FiveSixths_WitnessD7_056
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 30, witnessCheck (witnessD7_056 j) = true ∧ (witnessD7_056 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
