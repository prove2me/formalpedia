-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_135
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.889129+00:00
-- url     : https://prove2.me/submissions/1fe72fb7-20d7-4b1e-8d3e-16a7204646a3

import Definitions.hex_f5.hex_c0.Def_RealPinwheel_FiveSixths_WitnessD8_135
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_135 j) = true ∧ (witnessD8_135 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
