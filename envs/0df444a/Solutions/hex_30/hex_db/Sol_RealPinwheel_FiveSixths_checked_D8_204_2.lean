-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_204
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:00.773055+00:00
-- url     : https://prove2.me/submissions/38cabcbe-d4fd-4d09-9e4c-341ecfcc226d

import Definitions.hex_11.hex_ad.Def_RealPinwheel_FiveSixths_WitnessD8_204
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD8_204 j) = true ∧ (witnessD8_204 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
