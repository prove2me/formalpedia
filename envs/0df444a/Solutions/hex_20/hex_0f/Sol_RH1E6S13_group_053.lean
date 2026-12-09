-- Prove2me | solution 1 for RH1E6S13.group_053
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:17:00.423051+00:00
-- url     : https://prove2.me/submissions/7e1a2b2c-893a-48cd-a4e1-86ac5d8b964c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e2.hex_89.Thm_RH1E6S13_part_053_0
import Theorems.hex_62.hex_7f.Thm_RH1E6S13_part_053_1
import Theorems.hex_dd.hex_f0.Thm_RH1E6S13_part_053_2
import Theorems.hex_53.hex_50.Thm_RH1E6S13_part_053_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_053 : RS5.BandZeros ((51045712119 : ℝ) / 65536) ((51081375195 : ℝ) / 65536) 1016 := by
  have g0 := part_053_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_053_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_053_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_053_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51045712119 : ℝ) / 65536) ((51081375195 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_053 <;> assumption
