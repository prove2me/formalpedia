-- Prove2me | solution 1 for RH1E6S10.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:08:34.067704+00:00
-- url     : https://prove2.me/submissions/a6da318a-595e-4ae4-b22e-0f0213b15a78

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_34.hex_f5.Thm_RH1E6S10_part_045_0
import Theorems.hex_d7.hex_6d.Thm_RH1E6S10_part_045_1
import Theorems.hex_4c.hex_3b.Thm_RH1E6S10_part_045_2
import Theorems.hex_b4.hex_e8.Thm_RH1E6S10_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_045 : RS5.BandZeros ((40960504699 : ℝ) / 65536) ((40996849604 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40960504699 : ℝ) / 65536) ((40996849604 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_045 <;> assumption
