-- Prove2me | solution 1 for RH1E6S17.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:22:39.078068+00:00
-- url     : https://prove2.me/submissions/4bca71df-cc4e-4cc4-b278-047d3e89247c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_33.hex_ac.Thm_RH1E6S17_part_045_0
import Theorems.hex_5a.hex_6d.Thm_RH1E6S17_part_045_1
import Theorems.hex_45.hex_f0.Thm_RH1E6S17_part_045_2
import Theorems.hex_b1.hex_e5.Thm_RH1E6S17_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_045 : RS5.BandZeros ((63836095626 : ℝ) / 65536) ((63871091723 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63836095626 : ℝ) / 65536) ((63871091723 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_045 <;> assumption
