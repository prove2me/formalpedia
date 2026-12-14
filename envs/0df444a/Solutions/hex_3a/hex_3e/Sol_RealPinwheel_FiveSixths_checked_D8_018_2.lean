-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_018
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.554537+00:00
-- url     : https://prove2.me/submissions/71e75d64-cd38-435c-a220-3021e895f350

import Definitions.hex_b0.hex_63.Def_RealPinwheel_FiveSixths_WitnessD8_018
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_018 j) = true ∧ (witnessD8_018 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
