-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_060
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.647165+00:00
-- url     : https://prove2.me/submissions/d2429a0e-5a08-4664-a142-6fd82a189ad8

import Definitions.hex_6c.hex_8f.Def_RealPinwheel_FiveSixths_WitnessD7_060
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 33, witnessCheck (witnessD7_060 j) = true ∧ (witnessD7_060 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
