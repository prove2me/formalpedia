-- Prove2me | solution 1 for RH1E6S06.group_041
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:06:57.767658+00:00
-- url     : https://prove2.me/submissions/256f4b03-fc34-4d94-a39c-88af4932a987

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_72.Thm_RH1E6S06_part_041_0
import Theorems.hex_13.hex_9d.Thm_RH1E6S06_part_041_1
import Theorems.hex_66.hex_d4.Thm_RH1E6S06_part_041_2
import Theorems.hex_25.hex_0e.Thm_RH1E6S06_part_041_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_041 : RS5.BandZeros ((27761065982 : ℝ) / 65536) ((27798697117 : ℝ) / 65536) 1016 := by
  have g0 := part_041_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_041_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_041_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_041_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27761065982 : ℝ) / 65536) ((27798697117 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_041 <;> assumption
