-- Prove2me | solution 1 for RH1E6S05.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:33:16.405042+00:00
-- url     : https://prove2.me/submissions/6e10b952-9df0-44b0-b2ab-c1c403f70907

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2a.hex_de.Thm_RH1E6S05_part_008_0
import Theorems.hex_a1.hex_7e.Thm_RH1E6S05_part_008_1
import Theorems.hex_17.hex_ab.Thm_RH1E6S05_part_008_2
import Theorems.hex_13.hex_dd.Thm_RH1E6S05_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_008 : RS5.BandZeros ((23243689430 : ℝ) / 65536) ((23281915030 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23243689430 : ℝ) / 65536) ((23281915030 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_008 <;> assumption
