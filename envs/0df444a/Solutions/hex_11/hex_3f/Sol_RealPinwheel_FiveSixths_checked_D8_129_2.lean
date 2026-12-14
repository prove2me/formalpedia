-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_129
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.105582+00:00
-- url     : https://prove2.me/submissions/ab1f5c00-ec53-4d49-bf7e-03cfb8270201

import Definitions.hex_32.hex_8a.Def_RealPinwheel_FiveSixths_WitnessD8_129
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_129 j) = true ∧ (witnessD8_129 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
