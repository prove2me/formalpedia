-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_D7_048
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.435864+00:00
-- url     : https://prove2.me/submissions/1fcedb1c-5fb4-4aef-80d8-bbe010a706b3

import Definitions.hex_10.hex_7d.Def_RealPinwheel_FiveSixths_WitnessD7_048
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD7_048 j) = true ∧ (witnessD7_048 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
