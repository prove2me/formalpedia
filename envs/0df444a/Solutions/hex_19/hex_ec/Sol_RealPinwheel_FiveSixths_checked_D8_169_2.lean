-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_169
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.314086+00:00
-- url     : https://prove2.me/submissions/3f411d9c-40ff-46d2-bda2-9690055024df

import Definitions.hex_9c.hex_4e.Def_RealPinwheel_FiveSixths_WitnessD8_169
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_169 j) = true ∧ (witnessD8_169 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
