-- Prove2me | solution 1 for RH1E6S14.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:44:00.121802+00:00
-- url     : https://prove2.me/submissions/26e7130b-b628-48f2-9b03-ead32a504316

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7e.hex_0a.Thm_RH1E6S14_part_052_0
import Theorems.hex_8a.hex_6e.Thm_RH1E6S14_part_052_1
import Theorems.hex_72.hex_3c.Thm_RH1E6S14_part_052_2
import Theorems.hex_a1.hex_ad.Thm_RH1E6S14_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_052 : RS5.BandZeros ((54276856603 : ℝ) / 65536) ((54312291783 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54276856603 : ℝ) / 65536) ((54312291783 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_052 <;> assumption
