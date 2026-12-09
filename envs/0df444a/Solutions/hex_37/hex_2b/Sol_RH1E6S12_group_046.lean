-- Prove2me | solution 1 for RH1E6S12.group_046
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:53:21.829478+00:00
-- url     : https://prove2.me/submissions/d186e923-9871-4b57-9b5d-d52e7fe48331

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b4.hex_d3.Thm_RH1E6S12_part_046_0
import Theorems.hex_02.hex_b0.Thm_RH1E6S12_part_046_1
import Theorems.hex_17.hex_ad.Thm_RH1E6S12_part_046_2
import Theorems.hex_17.hex_46.Thm_RH1E6S12_part_046_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_046 : RS5.BandZeros ((47528700115 : ℝ) / 65536) ((47564616835 : ℝ) / 65536) 1016 := by
  have g0 := part_046_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_046_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_046_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_046_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47528700115 : ℝ) / 65536) ((47564616835 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_046 <;> assumption
