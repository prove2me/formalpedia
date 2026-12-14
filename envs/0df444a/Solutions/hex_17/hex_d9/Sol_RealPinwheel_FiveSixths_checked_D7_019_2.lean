-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_019
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.905428+00:00
-- url     : https://prove2.me/submissions/a6349b08-7077-41e9-a5a5-1ad10fb4f233

import Definitions.hex_18.hex_f2.Def_RealPinwheel_FiveSixths_WitnessD7_019
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD7_019 j) = true ∧ (witnessD7_019 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
