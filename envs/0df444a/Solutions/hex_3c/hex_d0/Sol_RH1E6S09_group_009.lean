-- Prove2me | solution 1 for RH1E6S09.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:47:32.736238+00:00
-- url     : https://prove2.me/submissions/8af8682e-8f28-4d41-84c9-4d9c49618804

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c2.hex_6e.Thm_RH1E6S09_part_009_0
import Theorems.hex_79.hex_1f.Thm_RH1E6S09_part_009_1
import Theorems.hex_83.hex_26.Thm_RH1E6S09_part_009_2
import Theorems.hex_9a.hex_52.Thm_RH1E6S09_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_009 : RS5.BandZeros ((36375521899 : ℝ) / 65536) ((36412254222 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36375521899 : ℝ) / 65536) ((36412254222 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_009 <;> assumption
