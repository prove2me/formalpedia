-- Prove2me | solution 1 for RH1E6S06.group_046
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:21:37.916271+00:00
-- url     : https://prove2.me/submissions/8d4f7859-cc4e-4870-9418-2deb29ea03a3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_db.hex_bd.Thm_RH1E6S06_part_046_0
import Theorems.hex_42.hex_7d.Thm_RH1E6S06_part_046_1
import Theorems.hex_16.hex_5d.Thm_RH1E6S06_part_046_2
import Theorems.hex_73.hex_92.Thm_RH1E6S06_part_046_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_046 : RS5.BandZeros ((27949161023 : ℝ) / 65536) ((27986748827 : ℝ) / 65536) 1016 := by
  have g0 := part_046_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_046_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_046_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_046_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27949161023 : ℝ) / 65536) ((27986748827 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_046 <;> assumption
