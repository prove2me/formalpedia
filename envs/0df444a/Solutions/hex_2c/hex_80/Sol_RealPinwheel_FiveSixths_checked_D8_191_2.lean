-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_191
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.967154+00:00
-- url     : https://prove2.me/submissions/97dde341-be21-42d1-9a80-4779ced2c150

import Definitions.hex_8b.hex_b8.Def_RealPinwheel_FiveSixths_WitnessD8_191
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 21, witnessCheck (witnessD8_191 j) = true ∧ (witnessD8_191 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
