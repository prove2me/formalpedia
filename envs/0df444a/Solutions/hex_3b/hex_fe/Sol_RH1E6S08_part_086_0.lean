-- Prove2me | solution 1 for RH1E6S08.part_086_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:01:04.742101+00:00
-- url     : https://prove2.me/submissions/51c6fb97-2bae-4218-b4f5-788f99ef0172

import Definitions.hex_40.hex_d7.Def_RH1E6S08_D086_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0688 : RS5.BandZeros ((35943190002 : ℝ) / 65536) ((35947799669 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0688.s0 RH1E6S08_0688.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0688.s0 RH1E6S08_0688.rest = RH1E6S08_0688.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0688.s0 :: RH1E6S08_0688.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0688.s0.t = ((35943190002 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0688.s0]
  have e1 : RH1E6S08_0688.sL.t = ((35947799669 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0688.sL]
  rw [e0, e1] at h
  exact h

theorem band_0689 : RS5.BandZeros ((35947799669 : ℝ) / 65536) ((35952396192 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0689.s0 RH1E6S08_0689.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0689.s0 RH1E6S08_0689.rest = RH1E6S08_0689.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0689.s0 :: RH1E6S08_0689.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0689.s0.t = ((35947799669 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0689.s0]
  have e1 : RH1E6S08_0689.sL.t = ((35952396192 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0689.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_0 : RS5.BandZeros ((35943190002 : ℝ) / 65536) ((35952396192 : ℝ) / 65536) 254 := by
  have g0 := band_0688
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0689
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35943190002 : ℝ) / 65536) ((35952396192 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_086_0 <;> assumption
