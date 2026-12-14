-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_109
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.06112+00:00
-- url     : https://prove2.me/submissions/015b9c84-1814-4753-9cf1-2505b8c16291

import Definitions.hex_ea.hex_f7.Def_RealPinwheel_FiveSixths_WitnessD8_109
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_109 j) = true ∧ (witnessD8_109 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
