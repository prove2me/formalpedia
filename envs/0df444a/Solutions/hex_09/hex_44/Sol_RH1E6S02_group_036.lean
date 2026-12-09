-- Prove2me | solution 1 for RH1E6S02.group_036
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:32:14.725459+00:00
-- url     : https://prove2.me/submissions/edca27e8-88ce-4cdc-aedd-019c225ec899

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c5.hex_ca.Thm_RH1E6S02_part_036_0
import Theorems.hex_34.hex_bd.Thm_RH1E6S02_part_036_1
import Theorems.hex_c6.hex_55.Thm_RH1E6S02_part_036_2
import Theorems.hex_5f.hex_ac.Thm_RH1E6S02_part_036_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_036 : RS5.BandZeros ((14552407958 : ℝ) / 65536) ((14592350500 : ℝ) / 65536) 1016 := by
  have g0 := part_036_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_036_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_036_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_036_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14552407958 : ℝ) / 65536) ((14592350500 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_036 <;> assumption
