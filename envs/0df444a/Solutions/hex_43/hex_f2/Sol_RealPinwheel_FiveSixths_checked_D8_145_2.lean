-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_145
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.622722+00:00
-- url     : https://prove2.me/submissions/b91e1156-9cf4-48e0-952c-4ea2f4c23f8d

import Definitions.hex_61.hex_0c.Def_RealPinwheel_FiveSixths_WitnessD8_145
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_145 j) = true ∧ (witnessD8_145 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
