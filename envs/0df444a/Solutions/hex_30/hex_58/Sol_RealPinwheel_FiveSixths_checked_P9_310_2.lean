-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_P9_310
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:18.375073+00:00
-- url     : https://prove2.me/submissions/1136dccc-963d-468f-a85e-cd8860911e85

import Definitions.hex_47.hex_72.Def_RealPinwheel_FiveSixths_WitnessP9_310
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 57, witnessCheck (witnessP9_310 j) = true ∧ (witnessP9_310 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
