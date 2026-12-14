-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_113
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:08.969193+00:00
-- url     : https://prove2.me/submissions/0c1178ab-07ba-4ccc-b737-bcba4b01f801

import Definitions.hex_be.hex_e0.Def_RealPinwheel_FiveSixths_WitnessD8_113
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_113 j) = true ∧ (witnessD8_113 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
