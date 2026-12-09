-- Prove2me | solution 1 for RH1E6S02.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:22:30.409545+00:00
-- url     : https://prove2.me/submissions/600f96a9-aef9-4d14-b7c3-2d85355fb046

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e2.hex_6d.Thm_RH1E6S02_part_003_0
import Theorems.hex_cd.hex_81.Thm_RH1E6S02_part_003_1
import Theorems.hex_1e.hex_7c.Thm_RH1E6S02_part_003_2
import Theorems.hex_f6.hex_3c.Thm_RH1E6S02_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_003 : RS5.BandZeros ((13228207523 : ℝ) / 65536) ((13268520125 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13228207523 : ℝ) / 65536) ((13268520125 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_003 <;> assumption
