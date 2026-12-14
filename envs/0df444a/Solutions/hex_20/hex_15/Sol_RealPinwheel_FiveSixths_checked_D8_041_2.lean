-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_041
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.875717+00:00
-- url     : https://prove2.me/submissions/160828b0-17b7-4c6f-a1ed-65022a176e80

import Definitions.hex_10.hex_e0.Def_RealPinwheel_FiveSixths_WitnessD8_041
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_041 j) = true ∧ (witnessD8_041 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
