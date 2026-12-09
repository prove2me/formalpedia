-- Prove2me | solution 1 for RH1E6S09.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:28:44.900328+00:00
-- url     : https://prove2.me/submissions/e160eb97-0cb8-425d-89fc-e1179ee6ec84

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_51.hex_86.Thm_RH1E6S09_part_045_0
import Theorems.hex_17.hex_c0.Thm_RH1E6S09_part_045_1
import Theorems.hex_40.hex_63.Thm_RH1E6S09_part_045_2
import Theorems.hex_20.hex_15.Thm_RH1E6S09_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_045 : RS5.BandZeros ((37695878570 : ℝ) / 65536) ((37732484666 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37695878570 : ℝ) / 65536) ((37732484666 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_045 <;> assumption
