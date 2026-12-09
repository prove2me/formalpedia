-- Prove2me | solution 1 for RH1E6S15.group_049
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T11:00:56.705201+00:00
-- url     : https://prove2.me/submissions/5288fe3a-99a3-473b-9306-ecdf95b194a1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a7.hex_9a.Thm_RH1E6S15_part_049_0
import Theorems.hex_30.hex_cc.Thm_RH1E6S15_part_049_1
import Theorems.hex_eb.hex_37.Thm_RH1E6S15_part_049_2
import Theorems.hex_0e.hex_79.Thm_RH1E6S15_part_049_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_049 : RS5.BandZeros ((57438356976 : ℝ) / 65536) ((57473688397 : ℝ) / 65536) 1016 := by
  have g0 := part_049_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_049_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_049_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_049_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57438356976 : ℝ) / 65536) ((57473688397 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_049 <;> assumption
