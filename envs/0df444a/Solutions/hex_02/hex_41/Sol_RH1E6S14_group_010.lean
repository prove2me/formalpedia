-- Prove2me | solution 1 for RH1E6S14.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:15:07.332176+00:00
-- url     : https://prove2.me/submissions/5939075b-3c7d-4360-94dc-7ef5a8cd0d44

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9a.hex_06.Thm_RH1E6S14_part_010_0
import Theorems.hex_80.hex_eb.Thm_RH1E6S14_part_010_1
import Theorems.hex_77.hex_60.Thm_RH1E6S14_part_010_2
import Theorems.hex_f9.hex_d9.Thm_RH1E6S14_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_010 : RS5.BandZeros ((52784613133 : ℝ) / 65536) ((52820175604 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52784613133 : ℝ) / 65536) ((52820175604 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_010 <;> assumption
