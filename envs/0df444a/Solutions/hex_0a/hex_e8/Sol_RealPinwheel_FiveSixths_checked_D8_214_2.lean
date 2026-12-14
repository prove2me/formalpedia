-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_214
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.33348+00:00
-- url     : https://prove2.me/submissions/58f9cde5-38be-47f1-95d8-5053c106df1e

import Definitions.hex_a1.hex_66.Def_RealPinwheel_FiveSixths_WitnessD8_214
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD8_214 j) = true ∧ (witnessD8_214 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
