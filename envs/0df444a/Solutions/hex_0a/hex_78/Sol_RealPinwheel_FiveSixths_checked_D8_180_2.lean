-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_180
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.535739+00:00
-- url     : https://prove2.me/submissions/cfd420dc-8d37-4539-a76a-e051f8745968

import Definitions.hex_83.hex_68.Def_RealPinwheel_FiveSixths_WitnessD8_180
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_180 j) = true ∧ (witnessD8_180 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
