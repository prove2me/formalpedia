-- Prove2me | solution 1 for RH1E6S17.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:59:20.036103+00:00
-- url     : https://prove2.me/submissions/f2715b73-44eb-420d-8caa-83a6f7b6157d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_55.hex_76.Thm_RH1E6S17_part_004_0
import Theorems.hex_48.hex_9f.Thm_RH1E6S17_part_004_1
import Theorems.hex_b9.hex_0a.Thm_RH1E6S17_part_004_2
import Theorems.hex_4c.hex_56.Thm_RH1E6S17_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_004 : RS5.BandZeros ((62399524053 : ℝ) / 65536) ((62434586905 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62399524053 : ℝ) / 65536) ((62434586905 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_004 <;> assumption
