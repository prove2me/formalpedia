-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.747158+00:00
-- url     : https://prove2.me/submissions/bc00877c-0137-427a-bba1-5da3068bf5e1

import Definitions.hex_4f.hex_2a.Def_RealPinwheel_FiveSixths_WitnessD7_043
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD7_043 j) = true ∧ (witnessD7_043 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
