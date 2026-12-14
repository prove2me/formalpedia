-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.583528+00:00
-- url     : https://prove2.me/submissions/dabad013-c3f8-4b2c-925e-3d7fa1bfdc5a

import Definitions.hex_0f.hex_eb.Def_RealPinwheel_FiveSixths_WitnessD8_010
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 3, witnessCheck (witnessD8_010 j) = true ∧ (witnessD8_010 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
