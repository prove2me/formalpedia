-- Prove2me | solution 1 for RH1E6S12.part_077_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:01:42.119582+00:00
-- url     : https://prove2.me/submissions/7b78888f-96e9-4087-b2c1-ede20966b936

import Definitions.hex_dc.hex_00.Def_RH1E6S12_D077_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0616 : RS5.BandZeros ((48640235553 : ℝ) / 65536) ((48644716703 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0616.s0 RH1E6S12_0616.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0616.s0 RH1E6S12_0616.rest = RH1E6S12_0616.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0616.s0 :: RH1E6S12_0616.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0616.s0.t = ((48640235553 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0616.s0]
  have e1 : RH1E6S12_0616.sL.t = ((48644716703 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0616.sL]
  rw [e0, e1] at h
  exact h

theorem band_0617 : RS5.BandZeros ((48644716703 : ℝ) / 65536) ((48649193090 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0617.s0 RH1E6S12_0617.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0617.s0 RH1E6S12_0617.rest = RH1E6S12_0617.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0617.s0 :: RH1E6S12_0617.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0617.s0.t = ((48644716703 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0617.s0]
  have e1 : RH1E6S12_0617.sL.t = ((48649193090 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0617.sL]
  rw [e0, e1] at h
  exact h

theorem part_077_0 : RS5.BandZeros ((48640235553 : ℝ) / 65536) ((48649193090 : ℝ) / 65536) 254 := by
  have g0 := band_0616
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0617
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48640235553 : ℝ) / 65536) ((48649193090 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_077_0 <;> assumption
