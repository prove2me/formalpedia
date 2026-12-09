-- Prove2me | solution 1 for RH1E6S12.group_012
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:14:08.393801+00:00
-- url     : https://prove2.me/submissions/219f096f-08ff-4278-bb2d-44494bd491a9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ae.hex_8e.Thm_RH1E6S12_part_012_0
import Theorems.hex_b8.hex_67.Thm_RH1E6S12_part_012_1
import Theorems.hex_ed.hex_c2.Thm_RH1E6S12_part_012_2
import Theorems.hex_2d.hex_92.Thm_RH1E6S12_part_012_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_012 : RS5.BandZeros ((46307043072 : ℝ) / 65536) ((46343005691 : ℝ) / 65536) 1016 := by
  have g0 := part_012_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_012_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_012_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_012_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46307043072 : ℝ) / 65536) ((46343005691 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_012 <;> assumption
