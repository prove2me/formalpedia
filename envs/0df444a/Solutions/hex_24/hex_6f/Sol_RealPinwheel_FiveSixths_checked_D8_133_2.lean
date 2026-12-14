-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_133
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.937732+00:00
-- url     : https://prove2.me/submissions/8b87488b-b726-41f9-a3d7-857f594d16a6

import Definitions.hex_11.hex_5d.Def_RealPinwheel_FiveSixths_WitnessD8_133
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_133 j) = true ∧ (witnessD8_133 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
