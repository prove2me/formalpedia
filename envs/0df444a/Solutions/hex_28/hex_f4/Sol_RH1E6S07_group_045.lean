-- Prove2me | solution 1 for RH1E6S07.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:13:29.348613+00:00
-- url     : https://prove2.me/submissions/796de58e-8fce-4fae-a212-70988b0018ef

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5e.hex_fc.Thm_RH1E6S07_part_045_0
import Theorems.hex_21.hex_02.Thm_RH1E6S07_part_045_1
import Theorems.hex_e7.hex_c9.Thm_RH1E6S07_part_045_2
import Theorems.hex_87.hex_75.Thm_RH1E6S07_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_045 : RS5.BandZeros ((31171059518 : ℝ) / 65536) ((31208293885 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31171059518 : ℝ) / 65536) ((31208293885 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_045 <;> assumption
