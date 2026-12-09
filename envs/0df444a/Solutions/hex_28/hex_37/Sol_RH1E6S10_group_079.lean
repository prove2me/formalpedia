-- Prove2me | solution 1 for RH1E6S10.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:41:13.825298+00:00
-- url     : https://prove2.me/submissions/d1dcdf78-d0b0-46bc-8f2b-fe9c63ddcf81

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_47.hex_a7.Thm_RH1E6S10_part_079_0
import Theorems.hex_ca.hex_63.Thm_RH1E6S10_part_079_1
import Theorems.hex_a2.hex_39.Thm_RH1E6S10_part_079_2
import Theorems.hex_1a.hex_32.Thm_RH1E6S10_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_079 : RS5.BandZeros ((42194973803 : ℝ) / 65536) ((42231234140 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42194973803 : ℝ) / 65536) ((42231234140 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_079 <;> assumption
