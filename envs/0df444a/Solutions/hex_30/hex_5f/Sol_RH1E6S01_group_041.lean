-- Prove2me | solution 1 for RH1E6S01.group_041
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:55:06.192862+00:00
-- url     : https://prove2.me/submissions/2d98887b-acc9-404c-85cd-2bcd464a090b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8b.hex_df.Thm_RH1E6S01_part_041_0
import Theorems.hex_fe.hex_dc.Thm_RH1E6S01_part_041_1
import Theorems.hex_47.hex_ef.Thm_RH1E6S01_part_041_2
import Theorems.hex_2d.hex_e9.Thm_RH1E6S01_part_041_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_041 : RS5.BandZeros ((11518364912 : ℝ) / 65536) ((11559197612 : ℝ) / 65536) 1016 := by
  have g0 := part_041_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_041_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_041_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_041_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11518364912 : ℝ) / 65536) ((11559197612 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_041 <;> assumption
