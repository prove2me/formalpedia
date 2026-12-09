-- Prove2me | solution 1 for RH1E6S07.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:28:18.041188+00:00
-- url     : https://prove2.me/submissions/b78ac896-e2e1-4e38-8859-fca7bb7e4598

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a0.hex_42.Thm_RH1E6S07_part_008_0
import Theorems.hex_83.hex_f1.Thm_RH1E6S07_part_008_1
import Theorems.hex_cf.hex_2a.Thm_RH1E6S07_part_008_2
import Theorems.hex_ac.hex_97.Thm_RH1E6S07_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_008 : RS5.BandZeros ((29790436616 : ℝ) / 65536) ((29827836736 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((29790436616 : ℝ) / 65536) ((29827836736 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_008 <;> assumption
