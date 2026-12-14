-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.791121+00:00
-- url     : https://prove2.me/submissions/c9d3ea6d-9ba5-4b6f-b0af-f833a71d0a55

import Definitions.hex_f1.hex_4e.Def_RealPinwheel_FiveSixths_WitnessD7_007
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD7_007 j) = true ∧ (witnessD7_007 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
