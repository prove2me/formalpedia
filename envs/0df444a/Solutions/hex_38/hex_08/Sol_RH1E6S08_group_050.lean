-- Prove2me | solution 1 for RH1E6S08.group_050
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:35:28.23317+00:00
-- url     : https://prove2.me/submissions/69b09a13-f4d7-40c8-bd9a-be1ac6543985

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1f.hex_db.Thm_RH1E6S08_part_050_0
import Theorems.hex_5d.hex_c9.Thm_RH1E6S08_part_050_1
import Theorems.hex_62.hex_a3.Thm_RH1E6S08_part_050_2
import Theorems.hex_55.hex_65.Thm_RH1E6S08_part_050_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_050 : RS5.BandZeros ((34617191381 : ℝ) / 65536) ((34654071086 : ℝ) / 65536) 1016 := by
  have g0 := part_050_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_050_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_050_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_050_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34617191381 : ℝ) / 65536) ((34654071086 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_050 <;> assumption
