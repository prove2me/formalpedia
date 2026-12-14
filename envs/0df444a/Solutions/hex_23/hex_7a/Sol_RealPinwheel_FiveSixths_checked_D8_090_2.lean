-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_090
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.188613+00:00
-- url     : https://prove2.me/submissions/46f44137-0dd0-46eb-b54c-91e4f89f1d3e

import Definitions.hex_be.hex_c0.Def_RealPinwheel_FiveSixths_WitnessD8_090
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_090 j) = true ∧ (witnessD8_090 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
