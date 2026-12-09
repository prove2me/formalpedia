-- Prove2me | solution 1 for RH1E6S07.group_016
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:48:34.814107+00:00
-- url     : https://prove2.me/submissions/07620b64-a062-4ff8-8c3e-a4f102f37169

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_86.hex_2f.Thm_RH1E6S07_part_016_0
import Theorems.hex_9a.hex_c5.Thm_RH1E6S07_part_016_1
import Theorems.hex_40.hex_e1.Thm_RH1E6S07_part_016_2
import Theorems.hex_21.hex_83.Thm_RH1E6S07_part_016_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_016 : RS5.BandZeros ((30089442354 : ℝ) / 65536) ((30126781671 : ℝ) / 65536) 1016 := by
  have g0 := part_016_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_016_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_016_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_016_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30089442354 : ℝ) / 65536) ((30126781671 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_016 <;> assumption
