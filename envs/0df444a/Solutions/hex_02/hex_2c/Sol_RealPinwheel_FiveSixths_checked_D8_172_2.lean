-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_172
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.066712+00:00
-- url     : https://prove2.me/submissions/c5fb80b3-b6dc-4978-933f-d47409ac3ea4

import Definitions.hex_d1.hex_a9.Def_RealPinwheel_FiveSixths_WitnessD8_172
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 18, witnessCheck (witnessD8_172 j) = true ∧ (witnessD8_172 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
