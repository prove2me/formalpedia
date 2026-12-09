-- Prove2me | solution 1 for RH1E6S15.group_075
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:48:35.574811+00:00
-- url     : https://prove2.me/submissions/ef8c81df-eaa7-45d3-b821-8c4494aa8928

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e1.hex_79.Thm_RH1E6S15_part_075_0
import Theorems.hex_11.hex_90.Thm_RH1E6S15_part_075_1
import Theorems.hex_c6.hex_d4.Thm_RH1E6S15_part_075_2
import Theorems.hex_96.hex_f3.Thm_RH1E6S15_part_075_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_075 : RS5.BandZeros ((58355990981 : ℝ) / 65536) ((58391250975 : ℝ) / 65536) 1016 := by
  have g0 := part_075_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_075_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_075_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_075_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58355990981 : ℝ) / 65536) ((58391250975 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_075 <;> assumption
