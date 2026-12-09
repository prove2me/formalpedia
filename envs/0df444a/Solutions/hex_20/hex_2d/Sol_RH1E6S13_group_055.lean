-- Prove2me | solution 1 for RH1E6S13.group_055
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:14:06.030255+00:00
-- url     : https://prove2.me/submissions/80e9fc8f-4756-4702-a087-092a50bb9b61

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c9.hex_98.Thm_RH1E6S13_part_055_0
import Theorems.hex_48.hex_68.Thm_RH1E6S13_part_055_1
import Theorems.hex_1f.hex_70.Thm_RH1E6S13_part_055_2
import Theorems.hex_94.hex_44.Thm_RH1E6S13_part_055_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_055 : RS5.BandZeros ((51117044925 : ℝ) / 65536) ((51152721309 : ℝ) / 65536) 1016 := by
  have g0 := part_055_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_055_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_055_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_055_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51117044925 : ℝ) / 65536) ((51152721309 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_055 <;> assumption
