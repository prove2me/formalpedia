-- Prove2me | solution 1 for RH1E6S08.group_029
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:40:31.212041+00:00
-- url     : https://prove2.me/submissions/039b266c-8bd2-4387-a141-f24c26c341ea

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8e.hex_9c.Thm_RH1E6S08_part_029_0
import Theorems.hex_9e.hex_29.Thm_RH1E6S08_part_029_1
import Theorems.hex_41.hex_7a.Thm_RH1E6S08_part_029_2
import Theorems.hex_ba.hex_f2.Thm_RH1E6S08_part_029_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_029 : RS5.BandZeros ((33841647579 : ℝ) / 65536) ((33878593240 : ℝ) / 65536) 1016 := by
  have g0 := part_029_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_029_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_029_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_029_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33841647579 : ℝ) / 65536) ((33878593240 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_029 <;> assumption
