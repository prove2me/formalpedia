-- Prove2me | solution 1 for RH1E6S10.group_062
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:56:13.938742+00:00
-- url     : https://prove2.me/submissions/c5f0fe9f-7b0a-4306-bbfd-48c04d527aeb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_27.hex_52.Thm_RH1E6S10_part_062_0
import Theorems.hex_ef.hex_39.Thm_RH1E6S10_part_062_1
import Theorems.hex_ff.hex_41.Thm_RH1E6S10_part_062_2
import Theorems.hex_f3.hex_d3.Thm_RH1E6S10_part_062_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_062 : RS5.BandZeros ((41578141344 : ℝ) / 65536) ((41614439066 : ℝ) / 65536) 1016 := by
  have g0 := part_062_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_062_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_062_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_062_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41578141344 : ℝ) / 65536) ((41614439066 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_062 <;> assumption
