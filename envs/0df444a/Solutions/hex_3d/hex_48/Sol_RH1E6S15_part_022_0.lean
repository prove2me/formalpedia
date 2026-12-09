-- Prove2me | solution 1 for RH1E6S15.part_022_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:06:40.065644+00:00
-- url     : https://prove2.me/submissions/0ac42805-6b1e-4a29-80c2-52b0559ad239

import Definitions.hex_57.hex_aa.Def_RH1E6S15_D022_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0176 : RS5.BandZeros ((56484115989 : ℝ) / 65536) ((56488530038 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0176.s0 RH1E6S15_0176.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0176.s0 RH1E6S15_0176.rest = RH1E6S15_0176.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0176.s0 :: RH1E6S15_0176.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0176.s0.t = ((56484115989 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0176.s0]
  have e1 : RH1E6S15_0176.sL.t = ((56488530038 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0176.sL]
  rw [e0, e1] at h
  exact h

theorem band_0177 : RS5.BandZeros ((56488530038 : ℝ) / 65536) ((56492944709 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0177.s0 RH1E6S15_0177.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0177.s0 RH1E6S15_0177.rest = RH1E6S15_0177.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0177.s0 :: RH1E6S15_0177.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0177.s0.t = ((56488530038 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0177.s0]
  have e1 : RH1E6S15_0177.sL.t = ((56492944709 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0177.sL]
  rw [e0, e1] at h
  exact h

theorem part_022_0 : RS5.BandZeros ((56484115989 : ℝ) / 65536) ((56492944709 : ℝ) / 65536) 254 := by
  have g0 := band_0176
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0177
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56484115989 : ℝ) / 65536) ((56492944709 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_022_0 <;> assumption
