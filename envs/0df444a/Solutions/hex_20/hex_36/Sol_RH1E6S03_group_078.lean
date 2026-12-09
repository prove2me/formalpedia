-- Prove2me | solution 1 for RH1E6S03.group_078
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:18:30.755228+00:00
-- url     : https://prove2.me/submissions/b78185d9-408d-4acc-9989-6d6e4c9a32bd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f7.hex_15.Thm_RH1E6S03_part_078_0
import Theorems.hex_7f.hex_2d.Thm_RH1E6S03_part_078_1
import Theorems.hex_b7.hex_8f.Thm_RH1E6S03_part_078_2
import Theorems.hex_bf.hex_9a.Thm_RH1E6S03_part_078_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_078 : RS5.BandZeros ((19439672189 : ℝ) / 65536) ((19478522305 : ℝ) / 65536) 1016 := by
  have g0 := part_078_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_078_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_078_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_078_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19439672189 : ℝ) / 65536) ((19478522305 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_078 <;> assumption
