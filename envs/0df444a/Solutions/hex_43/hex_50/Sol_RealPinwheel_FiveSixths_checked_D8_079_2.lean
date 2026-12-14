-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_079
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:54.145553+00:00
-- url     : https://prove2.me/submissions/2d09b810-414f-43e0-b9da-409ba7a76a90

import Definitions.hex_81.hex_4c.Def_RealPinwheel_FiveSixths_WitnessD8_079
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_079 j) = true ∧ (witnessD8_079 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
