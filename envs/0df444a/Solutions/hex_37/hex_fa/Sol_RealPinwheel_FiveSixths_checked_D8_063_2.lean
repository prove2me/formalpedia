-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_063
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.892608+00:00
-- url     : https://prove2.me/submissions/877f2e1c-0b1c-48a3-be78-1ba380170c98

import Definitions.hex_6f.hex_dc.Def_RealPinwheel_FiveSixths_WitnessD8_063
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_063 j) = true ∧ (witnessD8_063 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
