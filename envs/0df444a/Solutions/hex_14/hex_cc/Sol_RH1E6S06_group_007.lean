-- Prove2me | solution 1 for RH1E6S06.group_007
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:40:44.935403+00:00
-- url     : https://prove2.me/submissions/b2a0987c-f236-439b-8583-3198441450a2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c0.hex_b9.Thm_RH1E6S06_part_007_0
import Theorems.hex_9a.hex_72.Thm_RH1E6S06_part_007_1
import Theorems.hex_a2.hex_79.Thm_RH1E6S06_part_007_2
import Theorems.hex_f3.hex_9a.Thm_RH1E6S06_part_007_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_007 : RS5.BandZeros ((26479033152 : ℝ) / 65536) ((26516822473 : ℝ) / 65536) 1016 := by
  have g0 := part_007_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_007_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_007_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_007_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26479033152 : ℝ) / 65536) ((26516822473 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_007 <;> assumption
