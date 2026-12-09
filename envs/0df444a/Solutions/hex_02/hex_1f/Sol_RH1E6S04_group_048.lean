-- Prove2me | solution 1 for RH1E6S04.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:20:16.531104+00:00
-- url     : https://prove2.me/submissions/50c6be0f-baaa-410e-8670-81be36cc088c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_91.hex_8c.Thm_RH1E6S04_part_048_0
import Theorems.hex_e9.hex_ea.Thm_RH1E6S04_part_048_1
import Theorems.hex_e7.hex_50.Thm_RH1E6S04_part_048_2
import Theorems.hex_d5.hex_b0.Thm_RH1E6S04_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_048 : RS5.BandZeros ((21516848809 : ℝ) / 65536) ((21555364708 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21516848809 : ℝ) / 65536) ((21555364708 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_048 <;> assumption
