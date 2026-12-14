-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_221
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.885239+00:00
-- url     : https://prove2.me/submissions/5908408a-c741-4cd6-aabb-c8c06e952058

import Definitions.hex_51.hex_82.Def_RealPinwheel_FiveSixths_WitnessD8_221
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD8_221 j) = true ∧ (witnessD8_221 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
