-- Prove2me | solution 1 for RH1E6S09.group_023
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:29:06.869501+00:00
-- url     : https://prove2.me/submissions/ec2bf7c5-f104-4ec3-896b-d129da021f57

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1c.hex_3c.Thm_RH1E6S09_part_023_0
import Theorems.hex_56.hex_c2.Thm_RH1E6S09_part_023_1
import Theorems.hex_84.hex_b8.Thm_RH1E6S09_part_023_2
import Theorems.hex_c7.hex_74.Thm_RH1E6S09_part_023_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_023 : RS5.BandZeros ((36889469852 : ℝ) / 65536) ((36926169443 : ℝ) / 65536) 1016 := by
  have g0 := part_023_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_023_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_023_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_023_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36889469852 : ℝ) / 65536) ((36926169443 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_023 <;> assumption
