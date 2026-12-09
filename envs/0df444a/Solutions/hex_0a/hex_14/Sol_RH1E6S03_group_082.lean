-- Prove2me | solution 1 for RH1E6S03.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:28:27.843497+00:00
-- url     : https://prove2.me/submissions/b0a1ce74-297c-4fd0-9ad4-7aa8581316c9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9d.hex_cd.Thm_RH1E6S03_part_082_0
import Theorems.hex_e1.hex_27.Thm_RH1E6S03_part_082_1
import Theorems.hex_51.hex_6f.Thm_RH1E6S03_part_082_2
import Theorems.hex_5b.hex_1a.Thm_RH1E6S03_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_082 : RS5.BandZeros ((19595086895 : ℝ) / 65536) ((19633946547 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19595086895 : ℝ) / 65536) ((19633946547 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_082 <;> assumption
