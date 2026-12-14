-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.590481+00:00
-- url     : https://prove2.me/submissions/0fb24588-9cb3-4758-b150-f820b832d2f9

import Definitions.hex_f6.hex_92.Def_RealPinwheel_FiveSixths_WitnessD7_002
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD7_002 j) = true ∧ (witnessD7_002 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
