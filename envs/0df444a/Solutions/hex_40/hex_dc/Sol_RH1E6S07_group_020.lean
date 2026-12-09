-- Prove2me | solution 1 for RH1E6S07.group_020
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:03:32.948465+00:00
-- url     : https://prove2.me/submissions/1804319f-381d-48a7-8373-bd7f9052e54f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d9.hex_f9.Thm_RH1E6S07_part_020_0
import Theorems.hex_88.hex_de.Thm_RH1E6S07_part_020_1
import Theorems.hex_84.hex_9f.Thm_RH1E6S07_part_020_2
import Theorems.hex_6b.hex_92.Thm_RH1E6S07_part_020_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_020 : RS5.BandZeros ((30238824052 : ℝ) / 65536) ((30276167306 : ℝ) / 65536) 1016 := by
  have g0 := part_020_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_020_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_020_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_020_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30238824052 : ℝ) / 65536) ((30276167306 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_020 <;> assumption
