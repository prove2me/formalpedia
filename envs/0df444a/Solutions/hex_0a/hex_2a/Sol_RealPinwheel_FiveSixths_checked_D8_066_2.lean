-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_066
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.791784+00:00
-- url     : https://prove2.me/submissions/c0066448-f6c2-47a5-9b64-e84a28b1208a

import Definitions.hex_e0.hex_fc.Def_RealPinwheel_FiveSixths_WitnessD8_066
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_066 j) = true ∧ (witnessD8_066 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
