-- Prove2me | solution 1 for RH1E6S14.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:40:36.471068+00:00
-- url     : https://prove2.me/submissions/c9de96e1-e286-45b6-8cba-e1eee2775bfc

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f6.hex_4a.Thm_RH1E6S14_part_033_0
import Theorems.hex_1d.hex_44.Thm_RH1E6S14_part_033_1
import Theorems.hex_f1.hex_ee.Thm_RH1E6S14_part_033_2
import Theorems.hex_bd.hex_85.Thm_RH1E6S14_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_033 : RS5.BandZeros ((53602223304 : ℝ) / 65536) ((53637759062 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53602223304 : ℝ) / 65536) ((53637759062 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_033 <;> assumption
