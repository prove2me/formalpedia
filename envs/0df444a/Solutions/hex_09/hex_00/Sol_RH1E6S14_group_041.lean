-- Prove2me | solution 1 for RH1E6S14.group_041
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:04:53.395808+00:00
-- url     : https://prove2.me/submissions/d75f09c2-d863-4373-9c31-3d6e6ffa73a5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_10.hex_81.Thm_RH1E6S14_part_041_0
import Theorems.hex_ee.hex_64.Thm_RH1E6S14_part_041_1
import Theorems.hex_5d.hex_0c.Thm_RH1E6S14_part_041_2
import Theorems.hex_ae.hex_e1.Thm_RH1E6S14_part_041_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_041 : RS5.BandZeros ((53886344718 : ℝ) / 65536) ((53921857703 : ℝ) / 65536) 1016 := by
  have g0 := part_041_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_041_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_041_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_041_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53886344718 : ℝ) / 65536) ((53921857703 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_041 <;> assumption
