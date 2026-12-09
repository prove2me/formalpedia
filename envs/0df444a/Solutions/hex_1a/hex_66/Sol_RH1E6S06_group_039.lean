-- Prove2me | solution 1 for RH1E6S06.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:04:14.893024+00:00
-- url     : https://prove2.me/submissions/6eab0183-73ac-4ead-b20f-3b416a0abf28

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1b.hex_c5.Thm_RH1E6S06_part_039_0
import Theorems.hex_43.hex_29.Thm_RH1E6S06_part_039_1
import Theorems.hex_d3.hex_f0.Thm_RH1E6S06_part_039_2
import Theorems.hex_95.hex_54.Thm_RH1E6S06_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_039 : RS5.BandZeros ((27685797742 : ℝ) / 65536) ((27723441081 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27685797742 : ℝ) / 65536) ((27723441081 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_039 <;> assumption
