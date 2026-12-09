-- Prove2me | solution 1 for RH1E6S14.group_014
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:26:40.965341+00:00
-- url     : https://prove2.me/submissions/4fab1e40-29f9-4682-a265-192e7744ee88

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_72.hex_ac.Thm_RH1E6S14_part_014_0
import Theorems.hex_41.hex_34.Thm_RH1E6S14_part_014_1
import Theorems.hex_b6.hex_9f.Thm_RH1E6S14_part_014_2
import Theorems.hex_4c.hex_7d.Thm_RH1E6S14_part_014_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_014 : RS5.BandZeros ((52926874230 : ℝ) / 65536) ((52962438208 : ℝ) / 65536) 1016 := by
  have g0 := part_014_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_014_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_014_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_014_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52926874230 : ℝ) / 65536) ((52962438208 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_014 <;> assumption
