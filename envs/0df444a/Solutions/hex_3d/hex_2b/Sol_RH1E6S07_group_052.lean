-- Prove2me | solution 1 for RH1E6S07.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:34:06.837501+00:00
-- url     : https://prove2.me/submissions/dc827e0e-e02c-4774-a109-be435106d8b0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1b.hex_39.Thm_RH1E6S07_part_052_0
import Theorems.hex_f7.hex_92.Thm_RH1E6S07_part_052_1
import Theorems.hex_ec.hex_2d.Thm_RH1E6S07_part_052_2
import Theorems.hex_08.hex_80.Thm_RH1E6S07_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_052 : RS5.BandZeros ((31431639859 : ℝ) / 65536) ((31468855026 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31431639859 : ℝ) / 65536) ((31468855026 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_052 <;> assumption
