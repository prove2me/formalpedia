-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_183
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.517786+00:00
-- url     : https://prove2.me/submissions/c32b96fa-5aa6-4740-8e93-4996a69ba998

import Definitions.hex_eb.hex_57.Def_RealPinwheel_FiveSixths_WitnessD8_183
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_183 j) = true ∧ (witnessD8_183 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
