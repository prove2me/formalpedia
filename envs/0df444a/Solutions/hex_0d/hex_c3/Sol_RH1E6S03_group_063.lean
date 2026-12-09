-- Prove2me | solution 1 for RH1E6S03.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:46:22.942737+00:00
-- url     : https://prove2.me/submissions/a0447432-6154-48ba-8b09-2c1d888ad096

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0e.hex_1a.Thm_RH1E6S03_part_063_0
import Theorems.hex_04.hex_93.Thm_RH1E6S03_part_063_1
import Theorems.hex_45.hex_48.Thm_RH1E6S03_part_063_2
import Theorems.hex_da.hex_51.Thm_RH1E6S03_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_063 : RS5.BandZeros ((18855756284 : ℝ) / 65536) ((18894716672 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18855756284 : ℝ) / 65536) ((18894716672 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_063 <;> assumption
