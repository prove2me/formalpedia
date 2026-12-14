-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_015
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.99227+00:00
-- url     : https://prove2.me/submissions/7e1e647b-1404-4b09-820c-fbf3dd833812

import Definitions.hex_c4.hex_cc.Def_RealPinwheel_FiveSixths_WitnessD7_015
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD7_015 j) = true ∧ (witnessD7_015 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
