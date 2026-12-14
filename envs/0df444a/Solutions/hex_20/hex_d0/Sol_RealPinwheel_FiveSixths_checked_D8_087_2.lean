-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_087
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.683389+00:00
-- url     : https://prove2.me/submissions/16120b69-d384-45b7-906a-13eacd3f112e

import Definitions.hex_34.hex_1b.Def_RealPinwheel_FiveSixths_WitnessD8_087
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_087 j) = true ∧ (witnessD8_087 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
