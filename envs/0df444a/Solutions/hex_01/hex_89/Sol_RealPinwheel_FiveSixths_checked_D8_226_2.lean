-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_226
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.837727+00:00
-- url     : https://prove2.me/submissions/b9cc95e1-90b0-49c7-8cca-3d4e13b6422f

import Definitions.hex_c2.hex_c6.Def_RealPinwheel_FiveSixths_WitnessD8_226
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD8_226 j) = true ∧ (witnessD8_226 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
