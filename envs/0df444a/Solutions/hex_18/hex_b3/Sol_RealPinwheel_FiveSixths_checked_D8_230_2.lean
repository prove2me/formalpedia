-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_230
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.5111+00:00
-- url     : https://prove2.me/submissions/e9bc3144-02dd-4c13-9e20-456198d0350c

import Definitions.hex_d6.hex_b2.Def_RealPinwheel_FiveSixths_WitnessD8_230
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 30, witnessCheck (witnessD8_230 j) = true ∧ (witnessD8_230 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
