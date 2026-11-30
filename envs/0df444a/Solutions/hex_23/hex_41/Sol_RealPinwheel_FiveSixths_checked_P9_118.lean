-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_P9_118
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T06:56:53.848902+00:00
-- url     : https://prove2.me/submissions/e92a6b05-6246-4c87-a2a6-0abb58bd34b6

import Definitions.hex_7f.hex_49.Def_RealPinwheel_FiveSixths_WitnessP9_118
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 12, witnessCheck (witnessP9_118 j) = true ∧ (witnessP9_118 j).length ≤ 1800 := by
  intro j
  fin_cases j <;> decide +kernel
