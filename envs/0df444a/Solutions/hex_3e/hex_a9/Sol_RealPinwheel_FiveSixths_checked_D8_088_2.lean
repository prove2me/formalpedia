-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_088
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.69253+00:00
-- url     : https://prove2.me/submissions/4d464ec0-0bf6-4365-a70b-f73e4544ac06

import Definitions.hex_0b.hex_79.Def_RealPinwheel_FiveSixths_WitnessD8_088
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_088 j) = true ∧ (witnessD8_088 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
