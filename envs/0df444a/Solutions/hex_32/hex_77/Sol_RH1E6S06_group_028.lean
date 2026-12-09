-- Prove2me | solution 1 for RH1E6S06.group_028
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:32:28.731445+00:00
-- url     : https://prove2.me/submissions/0558355b-25a5-4c0a-a769-c96c224f34a7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c2.hex_c4.Thm_RH1E6S06_part_028_0
import Theorems.hex_fb.hex_e7.Thm_RH1E6S06_part_028_1
import Theorems.hex_24.hex_57.Thm_RH1E6S06_part_028_2
import Theorems.hex_d0.hex_d9.Thm_RH1E6S06_part_028_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_028 : RS5.BandZeros ((27271525485 : ℝ) / 65536) ((27309215301 : ℝ) / 65536) 1016 := by
  have g0 := part_028_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_028_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_028_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_028_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27271525485 : ℝ) / 65536) ((27309215301 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_028 <;> assumption
