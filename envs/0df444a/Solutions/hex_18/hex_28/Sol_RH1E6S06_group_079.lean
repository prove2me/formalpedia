-- Prove2me | solution 1 for RH1E6S06.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:37:36.435421+00:00
-- url     : https://prove2.me/submissions/46167b54-113f-4d21-a6b8-de25aaa9862d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_54.hex_0b.Thm_RH1E6S06_part_079_0
import Theorems.hex_f1.hex_9a.Thm_RH1E6S06_part_079_1
import Theorems.hex_c9.hex_69.Thm_RH1E6S06_part_079_2
import Theorems.hex_e2.hex_41.Thm_RH1E6S06_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_079 : RS5.BandZeros ((29187668213 : ℝ) / 65536) ((29225128358 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29187668213 : ℝ) / 65536) ((29225128358 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_079 <;> assumption
