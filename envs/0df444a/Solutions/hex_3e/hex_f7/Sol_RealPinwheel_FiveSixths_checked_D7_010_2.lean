-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.283201+00:00
-- url     : https://prove2.me/submissions/ab7f76e5-8401-4ff4-9c1d-177b0db6670b

import Definitions.hex_c8.hex_ea.Def_RealPinwheel_FiveSixths_WitnessD7_010
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD7_010 j) = true ∧ (witnessD7_010 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
