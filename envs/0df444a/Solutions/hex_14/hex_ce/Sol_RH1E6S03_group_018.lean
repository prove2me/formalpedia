-- Prove2me | solution 1 for RH1E6S03.group_018
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:03:14.947029+00:00
-- url     : https://prove2.me/submissions/fa39910f-5fb2-43b1-b21e-5168cb0d7a1f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d5.hex_0a.Thm_RH1E6S03_part_018_0
import Theorems.hex_bb.hex_42.Thm_RH1E6S03_part_018_1
import Theorems.hex_b8.hex_41.Thm_RH1E6S03_part_018_2
import Theorems.hex_ac.hex_3f.Thm_RH1E6S03_part_018_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_018 : RS5.BandZeros ((17093563945 : ℝ) / 65536) ((17132922064 : ℝ) / 65536) 1016 := by
  have g0 := part_018_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_018_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_018_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_018_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17093563945 : ℝ) / 65536) ((17132922064 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_018 <;> assumption
