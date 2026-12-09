-- Prove2me | solution 1 for RH1E6S14.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:19:37.545072+00:00
-- url     : https://prove2.me/submissions/3ece5bbb-b54f-4e9a-bb63-4b2ecbdecf35

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_33.hex_a0.Thm_RH1E6S14_part_063_0
import Theorems.hex_f5.hex_a7.Thm_RH1E6S14_part_063_1
import Theorems.hex_39.hex_15.Thm_RH1E6S14_part_063_2
import Theorems.hex_48.hex_c3.Thm_RH1E6S14_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_063 : RS5.BandZeros ((54667072240 : ℝ) / 65536) ((54702531017 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54667072240 : ℝ) / 65536) ((54702531017 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_063 <;> assumption
