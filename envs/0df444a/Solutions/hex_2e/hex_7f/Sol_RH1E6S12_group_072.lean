-- Prove2me | solution 1 for RH1E6S12.group_072
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:01:32.152654+00:00
-- url     : https://prove2.me/submissions/8f04f7bf-cc1f-4a15-b6a1-6096a2d1cb11

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ec.hex_72.Thm_RH1E6S12_part_072_0
import Theorems.hex_f7.hex_0a.Thm_RH1E6S12_part_072_1
import Theorems.hex_f1.hex_b2.Thm_RH1E6S12_part_072_2
import Theorems.hex_d9.hex_21.Thm_RH1E6S12_part_072_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_072 : RS5.BandZeros ((48461121821 : ℝ) / 65536) ((48496944767 : ℝ) / 65536) 1016 := by
  have g0 := part_072_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_072_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_072_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_072_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48461121821 : ℝ) / 65536) ((48496944767 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_072 <;> assumption
