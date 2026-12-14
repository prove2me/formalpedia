-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_040
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.935111+00:00
-- url     : https://prove2.me/submissions/d9dc289c-20db-417d-93d5-ab6ce33c3b21

import Definitions.hex_74.hex_f2.Def_RealPinwheel_FiveSixths_WitnessD7_040
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD7_040 j) = true ∧ (witnessD7_040 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
