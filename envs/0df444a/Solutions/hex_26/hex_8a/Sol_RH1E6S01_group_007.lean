-- Prove2me | solution 1 for RH1E6S01.group_007
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:44:14.003213+00:00
-- url     : https://prove2.me/submissions/e57d1e7d-dc40-4153-8eb1-d3692b2b9faa

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_14.hex_8c.Thm_RH1E6S01_part_007_0
import Theorems.hex_3d.hex_9b.Thm_RH1E6S01_part_007_1
import Theorems.hex_8e.hex_e5.Thm_RH1E6S01_part_007_2
import Theorems.hex_de.hex_24.Thm_RH1E6S01_part_007_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_007 : RS5.BandZeros ((10120487937 : ℝ) / 65536) ((10161852190 : ℝ) / 65536) 1016 := by
  have g0 := part_007_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_007_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_007_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_007_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10120487937 : ℝ) / 65536) ((10161852190 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_007 <;> assumption
