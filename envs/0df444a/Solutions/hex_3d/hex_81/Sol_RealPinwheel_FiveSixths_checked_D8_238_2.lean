-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_238
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.738494+00:00
-- url     : https://prove2.me/submissions/135ac88d-693f-4f5d-837e-fcb7a8d06238

import Definitions.hex_d3.hex_f0.Def_RealPinwheel_FiveSixths_WitnessD8_238
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 35, witnessCheck (witnessD8_238 j) = true ∧ (witnessD8_238 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
