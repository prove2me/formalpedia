-- Prove2me | solution 1 for RH1E6S14.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:35:19.631224+00:00
-- url     : https://prove2.me/submissions/1fff3b09-decc-4a82-aed1-a81b21f2cade

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e5.hex_16.Thm_RH1E6S14_part_017_0
import Theorems.hex_77.hex_2d.Thm_RH1E6S14_part_017_1
import Theorems.hex_80.hex_0e.Thm_RH1E6S14_part_017_2
import Theorems.hex_14.hex_a9.Thm_RH1E6S14_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_017 : RS5.BandZeros ((53033567098 : ℝ) / 65536) ((53069127308 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53033567098 : ℝ) / 65536) ((53069127308 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_017 <;> assumption
