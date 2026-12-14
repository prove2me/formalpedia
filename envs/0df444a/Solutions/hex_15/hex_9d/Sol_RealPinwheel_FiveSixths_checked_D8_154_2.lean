-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_154
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.644493+00:00
-- url     : https://prove2.me/submissions/f388244c-92ed-4bf7-9b9a-f1e51620b718

import Definitions.hex_57.hex_09.Def_RealPinwheel_FiveSixths_WitnessD8_154
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_154 j) = true ∧ (witnessD8_154 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
