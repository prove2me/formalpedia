-- Prove2me | solution 1 for RH1E6S02.group_053
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:08:28.45206+00:00
-- url     : https://prove2.me/submissions/b4d640c7-22ce-4712-9e05-541b3314d3da

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_33.hex_fd.Thm_RH1E6S02_part_053_0
import Theorems.hex_8e.hex_e8.Thm_RH1E6S02_part_053_1
import Theorems.hex_10.hex_12.Thm_RH1E6S02_part_053_2
import Theorems.hex_3a.hex_b8.Thm_RH1E6S02_part_053_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_053 : RS5.BandZeros ((15230040015 : ℝ) / 65536) ((15269790294 : ℝ) / 65536) 1016 := by
  have g0 := part_053_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_053_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_053_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_053_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15230040015 : ℝ) / 65536) ((15269790294 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_053 <;> assumption
