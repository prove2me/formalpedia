-- Prove2me | solution 1 for RH1E6S02.group_050
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:03:43.093568+00:00
-- url     : https://prove2.me/submissions/ed358a57-403e-430f-841f-b00d1851de16

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b7.hex_18.Thm_RH1E6S02_part_050_0
import Theorems.hex_0d.hex_94.Thm_RH1E6S02_part_050_1
import Theorems.hex_39.hex_fb.Thm_RH1E6S02_part_050_2
import Theorems.hex_88.hex_f6.Thm_RH1E6S02_part_050_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_050 : RS5.BandZeros ((15110679513 : ℝ) / 65536) ((15150480448 : ℝ) / 65536) 1016 := by
  have g0 := part_050_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_050_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_050_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_050_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15110679513 : ℝ) / 65536) ((15150480448 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_050 <;> assumption
