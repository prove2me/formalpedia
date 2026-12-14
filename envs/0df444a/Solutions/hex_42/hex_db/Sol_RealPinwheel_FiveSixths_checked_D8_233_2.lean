-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_233
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.38192+00:00
-- url     : https://prove2.me/submissions/e6e3c7bf-c697-4e06-9c38-6c7cc20ab3d2

import Definitions.hex_a9.hex_1a.Def_RealPinwheel_FiveSixths_WitnessD8_233
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 31, witnessCheck (witnessD8_233 j) = true ∧ (witnessD8_233 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
