-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.89792+00:00
-- url     : https://prove2.me/submissions/97b5d5de-6ce9-4edd-be2a-8f16608be176

import Definitions.hex_00.hex_76.Def_RealPinwheel_FiveSixths_WitnessD6_003
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD6_003 j) = true ∧ (witnessD6_003 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
