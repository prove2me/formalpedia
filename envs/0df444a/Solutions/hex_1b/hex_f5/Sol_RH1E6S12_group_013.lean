-- Prove2me | solution 1 for RH1E6S12.group_013
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:14:10.413082+00:00
-- url     : https://prove2.me/submissions/e9e5b33a-990f-4e63-a688-f625d9510828

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_65.hex_68.Thm_RH1E6S12_part_013_0
import Theorems.hex_7c.hex_ab.Thm_RH1E6S12_part_013_1
import Theorems.hex_e3.hex_ca.Thm_RH1E6S12_part_013_2
import Theorems.hex_39.hex_42.Thm_RH1E6S12_part_013_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_013 : RS5.BandZeros ((46343005691 : ℝ) / 65536) ((46378982200 : ℝ) / 65536) 1016 := by
  have g0 := part_013_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_013_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_013_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_013_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46343005691 : ℝ) / 65536) ((46378982200 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_013 <;> assumption
