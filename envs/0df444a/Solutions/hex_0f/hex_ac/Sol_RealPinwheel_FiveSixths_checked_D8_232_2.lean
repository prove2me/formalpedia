-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_232
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.495488+00:00
-- url     : https://prove2.me/submissions/3a32fda8-ccb6-4128-877b-a614832fed8a

import Definitions.hex_76.hex_24.Def_RealPinwheel_FiveSixths_WitnessD8_232
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 31, witnessCheck (witnessD8_232 j) = true ∧ (witnessD8_232 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
