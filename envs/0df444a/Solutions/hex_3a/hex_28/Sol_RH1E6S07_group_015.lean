-- Prove2me | solution 1 for RH1E6S07.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:45:57.631869+00:00
-- url     : https://prove2.me/submissions/06f135be-1d2b-43e7-ac15-81db2b3acf12

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_37.hex_af.Thm_RH1E6S07_part_015_0
import Theorems.hex_e5.hex_22.Thm_RH1E6S07_part_015_1
import Theorems.hex_ab.hex_a0.Thm_RH1E6S07_part_015_2
import Theorems.hex_b2.hex_13.Thm_RH1E6S07_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_015 : RS5.BandZeros ((30052078847 : ℝ) / 65536) ((30089442354 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30052078847 : ℝ) / 65536) ((30089442354 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_015 <;> assumption
