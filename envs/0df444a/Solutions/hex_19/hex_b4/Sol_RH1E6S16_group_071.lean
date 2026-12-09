-- Prove2me | solution 1 for RH1E6S16.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:31:10.823608+00:00
-- url     : https://prove2.me/submissions/bf510cad-d862-41eb-bad4-67be547fb92f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_36.hex_3a.Thm_RH1E6S16_part_071_0
import Theorems.hex_5b.hex_6c.Thm_RH1E6S16_part_071_1
import Theorems.hex_73.hex_8d.Thm_RH1E6S16_part_071_2
import Theorems.hex_6b.hex_2c.Thm_RH1E6S16_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_071 : RS5.BandZeros ((61479956565 : ℝ) / 65536) ((61515051364 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61479956565 : ℝ) / 65536) ((61515051364 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_071 <;> assumption
