-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_009
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.597239+00:00
-- url     : https://prove2.me/submissions/962bf553-5da7-4776-b700-33678b923f1b

import Definitions.hex_64.hex_51.Def_RealPinwheel_FiveSixths_WitnessD8_009
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 2, witnessCheck (witnessD8_009 j) = true ∧ (witnessD8_009 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
