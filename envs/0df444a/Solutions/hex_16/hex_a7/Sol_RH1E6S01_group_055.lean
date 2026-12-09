-- Prove2me | solution 1 for RH1E6S01.group_055
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:22:42.615177+00:00
-- url     : https://prove2.me/submissions/66ed361f-489f-4175-a3b0-0d92f56fb2a9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4d.hex_58.Thm_RH1E6S01_part_055_0
import Theorems.hex_f9.hex_8b.Thm_RH1E6S01_part_055_1
import Theorems.hex_d4.hex_49.Thm_RH1E6S01_part_055_2
import Theorems.hex_75.hex_1c.Thm_RH1E6S01_part_055_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_055 : RS5.BandZeros ((12089034583 : ℝ) / 65536) ((12129715754 : ℝ) / 65536) 1016 := by
  have g0 := part_055_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_055_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_055_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_055_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12089034583 : ℝ) / 65536) ((12129715754 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_055 <;> assumption
