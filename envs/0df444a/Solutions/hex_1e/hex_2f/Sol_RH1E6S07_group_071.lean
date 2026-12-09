-- Prove2me | solution 1 for RH1E6S07.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T02:24:50.023181+00:00
-- url     : https://prove2.me/submissions/73c58429-84e1-4183-a7dc-f5e272ccf6e1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ce.hex_bb.Thm_RH1E6S07_part_071_0
import Theorems.hex_d6.hex_c0.Thm_RH1E6S07_part_071_1
import Theorems.hex_8b.hex_1b.Thm_RH1E6S07_part_071_2
import Theorems.hex_dc.hex_6a.Thm_RH1E6S07_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_071 : RS5.BandZeros ((32137954123 : ℝ) / 65536) ((32175073564 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32137954123 : ℝ) / 65536) ((32175073564 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_071 <;> assumption
