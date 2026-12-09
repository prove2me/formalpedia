-- Prove2me | solution 1 for RH1E6S16.group_029
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:00:07.728478+00:00
-- url     : https://prove2.me/submissions/0606ef35-f211-411f-934a-cf7ff606d8ff

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b3.hex_90.Thm_RH1E6S16_part_029_0
import Theorems.hex_d3.hex_37.Thm_RH1E6S16_part_029_1
import Theorems.hex_8e.hex_a3.Thm_RH1E6S16_part_029_2
import Theorems.hex_3f.hex_0a.Thm_RH1E6S16_part_029_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_029 : RS5.BandZeros ((60003573650 : ℝ) / 65536) ((60038767874 : ℝ) / 65536) 1016 := by
  have g0 := part_029_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_029_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_029_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_029_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60003573650 : ℝ) / 65536) ((60038767874 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_029 <;> assumption
