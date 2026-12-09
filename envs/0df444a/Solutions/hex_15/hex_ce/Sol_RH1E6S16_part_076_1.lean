-- Prove2me | solution 1 for RH1E6S16.part_076_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:37:24.649798+00:00
-- url     : https://prove2.me/submissions/b48b6116-a7a5-40ec-bbbb-a6c99f0f1f0b

import Definitions.hex_f5.hex_68.Def_RH1E6S16_D076_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0610 : RS5.BandZeros ((61664269563 : ℝ) / 65536) ((61668663711 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0610.s0 RH1E6S16_0610.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0610.s0 RH1E6S16_0610.rest = RH1E6S16_0610.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0610.s0 :: RH1E6S16_0610.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0610.s0.t = ((61664269563 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0610.s0]
  have e1 : RH1E6S16_0610.sL.t = ((61668663711 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0610.sL]
  rw [e0, e1] at h
  exact h

theorem band_0611 : RS5.BandZeros ((61668663711 : ℝ) / 65536) ((61673063613 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0611.s0 RH1E6S16_0611.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0611.s0 RH1E6S16_0611.rest = RH1E6S16_0611.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0611.s0 :: RH1E6S16_0611.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0611.s0.t = ((61668663711 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0611.s0]
  have e1 : RH1E6S16_0611.sL.t = ((61673063613 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0611.sL]
  rw [e0, e1] at h
  exact h

theorem part_076_1 : RS5.BandZeros ((61664269563 : ℝ) / 65536) ((61673063613 : ℝ) / 65536) 254 := by
  have g0 := band_0610
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0611
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61664269563 : ℝ) / 65536) ((61673063613 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_076_1 <;> assumption
