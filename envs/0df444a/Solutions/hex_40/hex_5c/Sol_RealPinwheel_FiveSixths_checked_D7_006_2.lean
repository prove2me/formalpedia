-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:11.050933+00:00
-- url     : https://prove2.me/submissions/df9632a6-a169-4abc-ba5b-e41f90c4dc8c

import Definitions.hex_33.hex_af.Def_RealPinwheel_FiveSixths_WitnessD7_006
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD7_006 j) = true ∧ (witnessD7_006 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
