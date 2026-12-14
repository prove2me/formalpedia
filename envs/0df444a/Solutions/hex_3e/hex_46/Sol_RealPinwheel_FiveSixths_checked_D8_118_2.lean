-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_118
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.325851+00:00
-- url     : https://prove2.me/submissions/6cd144f8-3f77-49ac-b7ad-d965495e0028

import Definitions.hex_8f.hex_02.Def_RealPinwheel_FiveSixths_WitnessD8_118
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_118 j) = true ∧ (witnessD8_118 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
