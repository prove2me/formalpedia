-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_125
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.239485+00:00
-- url     : https://prove2.me/submissions/f7b5c1c0-ed5e-405f-a30a-215b38d86835

import Definitions.hex_95.hex_29.Def_RealPinwheel_FiveSixths_WitnessD8_125
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_125 j) = true ∧ (witnessD8_125 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
