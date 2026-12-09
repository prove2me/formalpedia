-- Prove2me | solution 1 for RH1E6S06.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:16:47.48852+00:00
-- url     : https://prove2.me/submissions/3f7c29ee-05ed-48d6-8083-e44a23ed7ee1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_81.hex_d4.Thm_RH1E6S06_part_022_0
import Theorems.hex_b1.hex_88.Thm_RH1E6S06_part_022_1
import Theorems.hex_1d.hex_62.Thm_RH1E6S06_part_022_2
import Theorems.hex_fb.hex_b4.Thm_RH1E6S06_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_022 : RS5.BandZeros ((27045303054 : ℝ) / 65536) ((27083043725 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27045303054 : ℝ) / 65536) ((27083043725 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_022 <;> assumption
