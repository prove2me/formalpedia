-- Prove2me | solution 1 for RH1E6S12.group_034
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:14:59.214461+00:00
-- url     : https://prove2.me/submissions/11b3b1e1-e5f3-4712-bdad-c1b9be525b27

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4e.hex_f4.Thm_RH1E6S12_part_034_0
import Theorems.hex_84.hex_b5.Thm_RH1E6S12_part_034_1
import Theorems.hex_8b.hex_96.Thm_RH1E6S12_part_034_2
import Theorems.hex_78.hex_7b.Thm_RH1E6S12_part_034_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_034 : RS5.BandZeros ((47097839388 : ℝ) / 65536) ((47133777111 : ℝ) / 65536) 1016 := by
  have g0 := part_034_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_034_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_034_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_034_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47097839388 : ℝ) / 65536) ((47133777111 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_034 <;> assumption
