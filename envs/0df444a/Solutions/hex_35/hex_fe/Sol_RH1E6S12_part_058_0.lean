-- Prove2me | solution 1 for RH1E6S12.part_058_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T10:14:11.945919+00:00
-- url     : https://prove2.me/submissions/7fe0dd25-eab8-4a31-a3bc-8bd6146b788b

import Definitions.hex_24.hex_73.Def_RH1E6S12_D058_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0464 : RS5.BandZeros ((47959240399 : ℝ) / 65536) ((47963734352 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0464.s0 RH1E6S12_0464.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0464.s0 RH1E6S12_0464.rest = RH1E6S12_0464.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0464.s0 :: RH1E6S12_0464.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0464.s0.t = ((47959240399 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0464.s0]
  have e1 : RH1E6S12_0464.sL.t = ((47963734352 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0464.sL]
  rw [e0, e1] at h
  exact h

theorem band_0465 : RS5.BandZeros ((47963734352 : ℝ) / 65536) ((47968195845 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0465.s0 RH1E6S12_0465.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0465.s0 RH1E6S12_0465.rest = RH1E6S12_0465.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0465.s0 :: RH1E6S12_0465.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0465.s0.t = ((47963734352 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0465.s0]
  have e1 : RH1E6S12_0465.sL.t = ((47968195845 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0465.sL]
  rw [e0, e1] at h
  exact h

theorem part_058_0 : RS5.BandZeros ((47959240399 : ℝ) / 65536) ((47968195845 : ℝ) / 65536) 254 := by
  have g0 := band_0464
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0465
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47959240399 : ℝ) / 65536) ((47968195845 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_058_0 <;> assumption
