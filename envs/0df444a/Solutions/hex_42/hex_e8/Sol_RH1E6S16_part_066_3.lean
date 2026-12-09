-- Prove2me | solution 1 for RH1E6S16.part_066_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:06:08.701917+00:00
-- url     : https://prove2.me/submissions/20bd1fcc-3c9f-403f-b001-07d3aa24283b

import Definitions.hex_7b.hex_fd.Def_RH1E6S16_D066_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0534 : RS5.BandZeros ((61330677911 : ℝ) / 65536) ((61335073847 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0534.s0 RH1E6S16_0534.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0534.s0 RH1E6S16_0534.rest = RH1E6S16_0534.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0534.s0 :: RH1E6S16_0534.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0534.s0.t = ((61330677911 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0534.s0]
  have e1 : RH1E6S16_0534.sL.t = ((61335073847 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0534.sL]
  rw [e0, e1] at h
  exact h

theorem band_0535 : RS5.BandZeros ((61335073847 : ℝ) / 65536) ((61339465276 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0535.s0 RH1E6S16_0535.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0535.s0 RH1E6S16_0535.rest = RH1E6S16_0535.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0535.s0 :: RH1E6S16_0535.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0535.s0.t = ((61335073847 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0535.s0]
  have e1 : RH1E6S16_0535.sL.t = ((61339465276 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0535.sL]
  rw [e0, e1] at h
  exact h

theorem part_066_3 : RS5.BandZeros ((61330677911 : ℝ) / 65536) ((61339465276 : ℝ) / 65536) 254 := by
  have g0 := band_0534
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0535
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61330677911 : ℝ) / 65536) ((61339465276 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_066_3 <;> assumption
