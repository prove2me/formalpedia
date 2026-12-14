-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_219
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.18062+00:00
-- url     : https://prove2.me/submissions/59c58d64-ae08-401b-aca4-8e79cac2e223

import Definitions.hex_81.hex_d2.Def_RealPinwheel_FiveSixths_WitnessD8_219
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD8_219 j) = true ∧ (witnessD8_219 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
