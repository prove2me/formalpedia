-- Prove2me | solution 1 for RH1E6S09.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:58:59.669645+00:00
-- url     : https://prove2.me/submissions/1e1a739f-4c60-4258-91d2-5de5b18f6aa0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f0.hex_c5.Thm_RH1E6S09_part_035_0
import Theorems.hex_25.hex_09.Thm_RH1E6S09_part_035_1
import Theorems.hex_03.hex_cd.Thm_RH1E6S09_part_035_2
import Theorems.hex_c9.hex_53.Thm_RH1E6S09_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_035 : RS5.BandZeros ((37329502493 : ℝ) / 65536) ((37366174253 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37329502493 : ℝ) / 65536) ((37366174253 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_035 <;> assumption
