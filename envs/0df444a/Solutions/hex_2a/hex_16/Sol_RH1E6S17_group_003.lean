-- Prove2me | solution 1 for RH1E6S17.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:56:13.72365+00:00
-- url     : https://prove2.me/submissions/54455851-62ab-426f-8f14-c65f004eb9e7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3a.hex_cc.Thm_RH1E6S17_part_003_0
import Theorems.hex_1e.hex_6c.Thm_RH1E6S17_part_003_1
import Theorems.hex_4c.hex_74.Thm_RH1E6S17_part_003_2
import Theorems.hex_51.hex_e8.Thm_RH1E6S17_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_003 : RS5.BandZeros ((62364425028 : ℝ) / 65536) ((62399524053 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62364425028 : ℝ) / 65536) ((62399524053 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_003 <;> assumption
