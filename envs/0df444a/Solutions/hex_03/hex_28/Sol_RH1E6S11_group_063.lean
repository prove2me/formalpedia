-- Prove2me | solution 1 for RH1E6S11.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:12:52.020241+00:00
-- url     : https://prove2.me/submissions/580d09b9-12aa-4ba4-9228-29c6810ebfcf

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_dc.hex_86.Thm_RH1E6S11_part_063_0
import Theorems.hex_89.hex_a3.Thm_RH1E6S11_part_063_1
import Theorems.hex_09.hex_62.Thm_RH1E6S11_part_063_2
import Theorems.hex_18.hex_a2.Thm_RH1E6S11_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_063 : RS5.BandZeros ((44875828670 : ℝ) / 65536) ((44911869910 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44875828670 : ℝ) / 65536) ((44911869910 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_063 <;> assumption
