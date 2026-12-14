-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_025
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.639743+00:00
-- url     : https://prove2.me/submissions/70eb966e-d01d-4d71-8904-c4ac5a2ab54c

import Definitions.hex_1d.hex_84.Def_RealPinwheel_FiveSixths_WitnessD7_025
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD7_025 j) = true ∧ (witnessD7_025 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
