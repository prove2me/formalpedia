-- Prove2me | solution 1 for RH1E6S04.group_040
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:02:48.118174+00:00
-- url     : https://prove2.me/submissions/17d07864-b491-4d53-97f1-d30791ce4c06

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b9.hex_de.Thm_RH1E6S04_part_040_0
import Theorems.hex_8e.hex_14.Thm_RH1E6S04_part_040_1
import Theorems.hex_00.hex_4f.Thm_RH1E6S04_part_040_2
import Theorems.hex_3f.hex_b2.Thm_RH1E6S04_part_040_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_040 : RS5.BandZeros ((21208577285 : ℝ) / 65536) ((21247134871 : ℝ) / 65536) 1016 := by
  have g0 := part_040_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_040_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_040_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_040_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21208577285 : ℝ) / 65536) ((21247134871 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_040 <;> assumption
