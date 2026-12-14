-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_130
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.435505+00:00
-- url     : https://prove2.me/submissions/8aeeea2f-0639-4f60-937b-7936db788150

import Definitions.hex_b8.hex_83.Def_RealPinwheel_FiveSixths_WitnessD8_130
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_130 j) = true ∧ (witnessD8_130 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
