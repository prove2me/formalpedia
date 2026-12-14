-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_021
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.609485+00:00
-- url     : https://prove2.me/submissions/41b99924-d0d3-471c-a5e9-43e371bcab5c

import Definitions.hex_57.hex_80.Def_RealPinwheel_FiveSixths_WitnessD7_021
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD7_021 j) = true ∧ (witnessD7_021 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
