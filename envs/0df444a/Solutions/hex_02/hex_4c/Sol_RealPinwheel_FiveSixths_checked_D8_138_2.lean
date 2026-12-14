-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_138
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.418481+00:00
-- url     : https://prove2.me/submissions/6a3731ac-0786-49fb-ba34-cc620f55a4ca

import Definitions.hex_a8.hex_3b.Def_RealPinwheel_FiveSixths_WitnessD8_138
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_138 j) = true ∧ (witnessD8_138 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
