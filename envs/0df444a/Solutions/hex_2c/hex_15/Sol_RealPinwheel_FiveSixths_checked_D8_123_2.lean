-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_123
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.585597+00:00
-- url     : https://prove2.me/submissions/bef1f63c-0d6e-4dc5-b53f-b8dad3a5efa2

import Definitions.hex_66.hex_f7.Def_RealPinwheel_FiveSixths_WitnessD8_123
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_123 j) = true ∧ (witnessD8_123 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
