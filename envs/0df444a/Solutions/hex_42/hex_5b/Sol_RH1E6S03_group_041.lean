-- Prove2me | solution 1 for RH1E6S03.group_041
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:52:28.710166+00:00
-- url     : https://prove2.me/submissions/9781ca85-df9f-4b9e-a3f9-000efb2505b6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3f.hex_2f.Thm_RH1E6S03_part_041_0
import Theorems.hex_85.hex_87.Thm_RH1E6S03_part_041_1
import Theorems.hex_02.hex_3c.Thm_RH1E6S03_part_041_2
import Theorems.hex_79.hex_aa.Thm_RH1E6S03_part_041_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_041 : RS5.BandZeros ((17996259937 : ℝ) / 65536) ((18035419118 : ℝ) / 65536) 1016 := by
  have g0 := part_041_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_041_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_041_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_041_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17996259937 : ℝ) / 65536) ((18035419118 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_041 <;> assumption
