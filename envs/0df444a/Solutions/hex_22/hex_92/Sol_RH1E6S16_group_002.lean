-- Prove2me | solution 1 for RH1E6S16.group_002
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:11:47.151002+00:00
-- url     : https://prove2.me/submissions/2873762f-7f57-4039-acf9-43fa0f590ae4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_44.hex_37.Thm_RH1E6S16_part_002_0
import Theorems.hex_04.hex_28.Thm_RH1E6S16_part_002_1
import Theorems.hex_c6.hex_14.Thm_RH1E6S16_part_002_2
import Theorems.hex_9c.hex_03.Thm_RH1E6S16_part_002_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_002 : RS5.BandZeros ((59052856022 : ℝ) / 65536) ((59088092078 : ℝ) / 65536) 1016 := by
  have g0 := part_002_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_002_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_002_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_002_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59052856022 : ℝ) / 65536) ((59088092078 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_002 <;> assumption
