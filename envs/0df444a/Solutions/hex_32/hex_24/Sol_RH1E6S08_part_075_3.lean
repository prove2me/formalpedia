-- Prove2me | solution 1 for RH1E6S08.part_075_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:33:21.408857+00:00
-- url     : https://prove2.me/submissions/52605084-2387-4073-b9ab-7432668da456

import Definitions.hex_4e.hex_9c.Def_RH1E6S08_D075_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0606 : RS5.BandZeros ((35566102273 : ℝ) / 65536) ((35570699154 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0606.s0 RH1E6S08_0606.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0606.s0 RH1E6S08_0606.rest = RH1E6S08_0606.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0606.s0 :: RH1E6S08_0606.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0606.s0.t = ((35566102273 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0606.s0]
  have e1 : RH1E6S08_0606.sL.t = ((35570699154 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0606.sL]
  rw [e0, e1] at h
  exact h

theorem band_0607 : RS5.BandZeros ((35570699154 : ℝ) / 65536) ((35575299089 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0607.s0 RH1E6S08_0607.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0607.s0 RH1E6S08_0607.rest = RH1E6S08_0607.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0607.s0 :: RH1E6S08_0607.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0607.s0.t = ((35570699154 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0607.s0]
  have e1 : RH1E6S08_0607.sL.t = ((35575299089 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0607.sL]
  rw [e0, e1] at h
  exact h

theorem part_075_3 : RS5.BandZeros ((35566102273 : ℝ) / 65536) ((35575299089 : ℝ) / 65536) 254 := by
  have g0 := band_0606
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0607
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35566102273 : ℝ) / 65536) ((35575299089 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_075_3 <;> assumption
