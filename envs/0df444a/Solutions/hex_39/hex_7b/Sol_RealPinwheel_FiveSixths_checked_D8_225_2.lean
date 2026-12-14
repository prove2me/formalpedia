-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.829604+00:00
-- url     : https://prove2.me/submissions/acc56580-0af9-45db-9495-8011021765dc

import Definitions.hex_3f.hex_e3.Def_RealPinwheel_FiveSixths_WitnessD8_225
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD8_225 j) = true ∧ (witnessD8_225 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
