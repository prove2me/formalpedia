-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_083
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.406485+00:00
-- url     : https://prove2.me/submissions/b843cca1-9c31-4f9f-b0de-681e16ca0ac9

import Definitions.hex_e1.hex_4d.Def_RealPinwheel_FiveSixths_WitnessD8_083
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_083 j) = true ∧ (witnessD8_083 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
