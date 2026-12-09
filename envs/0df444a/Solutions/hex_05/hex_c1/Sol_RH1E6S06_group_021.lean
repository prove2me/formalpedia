-- Prove2me | solution 1 for RH1E6S06.group_021
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:16:45.425716+00:00
-- url     : https://prove2.me/submissions/9de49702-f2a0-42e9-8ddc-34a92a7cfe5b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c4.hex_88.Thm_RH1E6S06_part_021_0
import Theorems.hex_0e.hex_01.Thm_RH1E6S06_part_021_1
import Theorems.hex_c2.hex_f5.Thm_RH1E6S06_part_021_2
import Theorems.hex_d5.hex_e4.Thm_RH1E6S06_part_021_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_021 : RS5.BandZeros ((27007597834 : ℝ) / 65536) ((27045303054 : ℝ) / 65536) 1016 := by
  have g0 := part_021_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_021_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_021_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_021_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27007597834 : ℝ) / 65536) ((27045303054 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_021 <;> assumption
