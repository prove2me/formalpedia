-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.593488+00:00
-- url     : https://prove2.me/submissions/977c965d-73e3-4db6-8e5f-639ff556f819

import Definitions.hex_49.hex_2a.Def_RealPinwheel_FiveSixths_WitnessD7_005
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD7_005 j) = true ∧ (witnessD7_005 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
