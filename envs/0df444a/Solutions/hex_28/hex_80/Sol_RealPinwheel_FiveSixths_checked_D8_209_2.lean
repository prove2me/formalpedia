-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_209
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:00.784231+00:00
-- url     : https://prove2.me/submissions/f88950fc-f289-4baf-a8b4-297f1147280a

import Definitions.hex_50.hex_78.Def_RealPinwheel_FiveSixths_WitnessD8_209
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD8_209 j) = true ∧ (witnessD8_209 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
