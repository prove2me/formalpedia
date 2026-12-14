-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_218
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:20.1947+00:00
-- url     : https://prove2.me/submissions/35dd9d8d-6e71-4627-ae23-0cf4ff5d8997

import Definitions.hex_ae.hex_fe.Def_RealPinwheel_FiveSixths_WitnessD8_218
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD8_218 j) = true ∧ (witnessD8_218 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
