-- Prove2me | solution 1 for RH1E6S09.part_040_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:04:25.900322+00:00
-- url     : https://prove2.me/submissions/21e32023-02e8-479e-8d96-eb99d1d0579a

import Definitions.hex_e8.hex_dc.Def_RH1E6S09_D040_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0326 : RS5.BandZeros ((37540217282 : ℝ) / 65536) ((37544793706 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0326.s0 RH1E6S09_0326.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0326.s0 RH1E6S09_0326.rest = RH1E6S09_0326.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0326.s0 :: RH1E6S09_0326.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0326.s0.t = ((37540217282 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0326.s0]
  have e1 : RH1E6S09_0326.sL.t = ((37544793706 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0326.sL]
  rw [e0, e1] at h
  exact h

theorem band_0327 : RS5.BandZeros ((37544793706 : ℝ) / 65536) ((37549369453 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0327.s0 RH1E6S09_0327.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0327.s0 RH1E6S09_0327.rest = RH1E6S09_0327.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0327.s0 :: RH1E6S09_0327.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0327.s0.t = ((37544793706 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0327.s0]
  have e1 : RH1E6S09_0327.sL.t = ((37549369453 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0327.sL]
  rw [e0, e1] at h
  exact h

theorem part_040_3 : RS5.BandZeros ((37540217282 : ℝ) / 65536) ((37549369453 : ℝ) / 65536) 254 := by
  have g0 := band_0326
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0327
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37540217282 : ℝ) / 65536) ((37549369453 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_040_3 <;> assumption
