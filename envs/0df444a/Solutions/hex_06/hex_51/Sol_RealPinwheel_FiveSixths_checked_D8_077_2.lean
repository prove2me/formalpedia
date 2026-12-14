-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_077
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.705613+00:00
-- url     : https://prove2.me/submissions/78e40a2f-234a-4826-8442-b57b1599550c

import Definitions.hex_b5.hex_5f.Def_RealPinwheel_FiveSixths_WitnessD8_077
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_077 j) = true ∧ (witnessD8_077 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
