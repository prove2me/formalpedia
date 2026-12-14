-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_020
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.312761+00:00
-- url     : https://prove2.me/submissions/adecc8aa-0766-4ada-a9f2-53e1d3b272e3

import Definitions.hex_4a.hex_4d.Def_RealPinwheel_FiveSixths_WitnessD8_020
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_020 j) = true ∧ (witnessD8_020 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
