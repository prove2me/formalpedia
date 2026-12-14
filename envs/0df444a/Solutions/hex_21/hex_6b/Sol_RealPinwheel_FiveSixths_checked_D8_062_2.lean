-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_062
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.872012+00:00
-- url     : https://prove2.me/submissions/6bc13f86-1aa2-4441-a9d4-28018a42ac90

import Definitions.hex_1d.hex_b6.Def_RealPinwheel_FiveSixths_WitnessD8_062
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_062 j) = true ∧ (witnessD8_062 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
