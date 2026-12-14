-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_022
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.305273+00:00
-- url     : https://prove2.me/submissions/55da6fd8-1d4b-412f-8ea6-a8f71a5b6ace

import Definitions.hex_34.hex_a3.Def_RealPinwheel_FiveSixths_WitnessD8_022
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_022 j) = true ∧ (witnessD8_022 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
