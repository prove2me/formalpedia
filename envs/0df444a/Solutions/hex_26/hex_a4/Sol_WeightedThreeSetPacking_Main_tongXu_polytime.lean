-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.tongXu_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:17:04.83227+00:00
-- url     : https://prove2.me/submissions/883232ab-48ff-4776-b3a1-c9b5fd197ec2

import Theorems.hex_a9.hex_cf.Thm_WeightedThreeSetPacking_Main_tongXu_eq_fueled
import Theorems.hex_c8.hex_b1.Thm_WeightedThreeSetPacking_Main_tongXuFueled_polytime

open WeightedThreeSetPacking.Main

theorem solution :
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput tongXuAlgorithm) := by
  rw [tongXu_eq_fueled]; exact tongXuFueled_polytime
