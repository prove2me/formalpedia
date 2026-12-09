-- Prove2me | solution 1 for RH1E6S08.group_026
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:21:53.670613+00:00
-- url     : https://prove2.me/submissions/309fbbd0-27e5-4f59-9433-d8ad9dc64d84

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4a.hex_04.Thm_RH1E6S08_part_026_0
import Theorems.hex_82.hex_70.Thm_RH1E6S08_part_026_1
import Theorems.hex_33.hex_21.Thm_RH1E6S08_part_026_2
import Theorems.hex_f9.hex_24.Thm_RH1E6S08_part_026_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_026 : RS5.BandZeros ((33730714410 : ℝ) / 65536) ((33767685645 : ℝ) / 65536) 1016 := by
  have g0 := part_026_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_026_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_026_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_026_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33730714410 : ℝ) / 65536) ((33767685645 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_026 <;> assumption
