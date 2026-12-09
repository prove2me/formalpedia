-- Prove2me | solution 1 for RH1E6S12.group_061
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T10:34:26.668149+00:00
-- url     : https://prove2.me/submissions/01733b57-a4f4-4f0f-ae9c-d1882952b564

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4d.hex_6e.Thm_RH1E6S12_part_061_0
import Theorems.hex_d0.hex_13.Thm_RH1E6S12_part_061_1
import Theorems.hex_6a.hex_61.Thm_RH1E6S12_part_061_2
import Theorems.hex_05.hex_b4.Thm_RH1E6S12_part_061_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_061 : RS5.BandZeros ((48066819428 : ℝ) / 65536) ((48102692684 : ℝ) / 65536) 1016 := by
  have g0 := part_061_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_061_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_061_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_061_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48066819428 : ℝ) / 65536) ((48102692684 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_061 <;> assumption
