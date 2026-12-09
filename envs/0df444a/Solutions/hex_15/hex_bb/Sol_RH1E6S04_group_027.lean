-- Prove2me | solution 1 for RH1E6S04.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:32:54.144962+00:00
-- url     : https://prove2.me/submissions/68d12eb3-3bbc-4b52-aa74-409d3d99f989

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4b.hex_3e.Thm_RH1E6S04_part_027_0
import Theorems.hex_40.hex_15.Thm_RH1E6S04_part_027_1
import Theorems.hex_f2.hex_3d.Thm_RH1E6S04_part_027_2
import Theorems.hex_62.hex_4d.Thm_RH1E6S04_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_027 : RS5.BandZeros ((20706735075 : ℝ) / 65536) ((20745377860 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20706735075 : ℝ) / 65536) ((20745377860 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_027 <;> assumption
