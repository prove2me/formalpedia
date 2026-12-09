-- Prove2me | solution 1 for RH1E6S01.group_050
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:11:39.865153+00:00
-- url     : https://prove2.me/submissions/014613fb-ac6f-49f7-b57e-9065dcb123cf

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cf.hex_04.Thm_RH1E6S01_part_050_0
import Theorems.hex_44.hex_5f.Thm_RH1E6S01_part_050_1
import Theorems.hex_97.hex_70.Thm_RH1E6S01_part_050_2
import Theorems.hex_07.hex_d0.Thm_RH1E6S01_part_050_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_050 : RS5.BandZeros ((11885558184 : ℝ) / 65536) ((11926266376 : ℝ) / 65536) 1016 := by
  have g0 := part_050_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_050_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_050_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_050_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11885558184 : ℝ) / 65536) ((11926266376 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_050 <;> assumption
