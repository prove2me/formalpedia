-- Prove2me | solution 1 for RH1E6S09.part_029_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:32:02.527176+00:00
-- url     : https://prove2.me/submissions/f3f3ff6c-c18e-4c7c-bdb4-bdb7152e3fec

import Definitions.hex_fb.hex_ac.Def_RH1E6S09_D029_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0238 : RS5.BandZeros ((37137063521 : ℝ) / 65536) ((37141644790 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0238.s0 RH1E6S09_0238.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0238.s0 RH1E6S09_0238.rest = RH1E6S09_0238.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0238.s0 :: RH1E6S09_0238.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0238.s0.t = ((37137063521 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0238.s0]
  have e1 : RH1E6S09_0238.sL.t = ((37141644790 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0238.sL]
  rw [e0, e1] at h
  exact h

theorem band_0239 : RS5.BandZeros ((37141644790 : ℝ) / 65536) ((37146214699 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0239.s0 RH1E6S09_0239.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0239.s0 RH1E6S09_0239.rest = RH1E6S09_0239.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0239.s0 :: RH1E6S09_0239.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0239.s0.t = ((37141644790 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0239.s0]
  have e1 : RH1E6S09_0239.sL.t = ((37146214699 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0239.sL]
  rw [e0, e1] at h
  exact h

theorem part_029_3 : RS5.BandZeros ((37137063521 : ℝ) / 65536) ((37146214699 : ℝ) / 65536) 254 := by
  have g0 := band_0238
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0239
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37137063521 : ℝ) / 65536) ((37146214699 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_029_3 <;> assumption
