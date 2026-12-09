-- Prove2me | solution 1 for RH1E6S02.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:36:48.723187+00:00
-- url     : https://prove2.me/submissions/f1ab06cf-965d-4535-a159-db2b736d3f2b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_87.hex_bf.Thm_RH1E6S02_part_009_0
import Theorems.hex_83.hex_95.Thm_RH1E6S02_part_009_1
import Theorems.hex_3b.hex_31.Thm_RH1E6S02_part_009_2
import Theorems.hex_b6.hex_35.Thm_RH1E6S02_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_009 : RS5.BandZeros ((13469893157 : ℝ) / 65536) ((13510107172 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13469893157 : ℝ) / 65536) ((13510107172 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_009 <;> assumption
