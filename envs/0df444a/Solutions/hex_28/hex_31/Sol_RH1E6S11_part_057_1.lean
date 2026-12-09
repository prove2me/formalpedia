-- Prove2me | solution 1 for RH1E6S11.part_057_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:44:37.398811+00:00
-- url     : https://prove2.me/submissions/043ce768-f056-477e-92db-8f1257a8b738

import Definitions.hex_a6.hex_de.Def_RH1E6S11_D057_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0458 : RS5.BandZeros ((44668380994 : ℝ) / 65536) ((44672891415 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0458.s0 RH1E6S11_0458.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0458.s0 RH1E6S11_0458.rest = RH1E6S11_0458.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0458.s0 :: RH1E6S11_0458.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0458.s0.t = ((44668380994 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0458.s0]
  have e1 : RH1E6S11_0458.sL.t = ((44672891415 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0458.sL]
  rw [e0, e1] at h
  exact h

theorem band_0459 : RS5.BandZeros ((44672891415 : ℝ) / 65536) ((44677410676 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0459.s0 RH1E6S11_0459.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0459.s0 RH1E6S11_0459.rest = RH1E6S11_0459.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0459.s0 :: RH1E6S11_0459.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0459.s0.t = ((44672891415 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0459.s0]
  have e1 : RH1E6S11_0459.sL.t = ((44677410676 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0459.sL]
  rw [e0, e1] at h
  exact h

theorem part_057_1 : RS5.BandZeros ((44668380994 : ℝ) / 65536) ((44677410676 : ℝ) / 65536) 254 := by
  have g0 := band_0458
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0459
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44668380994 : ℝ) / 65536) ((44677410676 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_057_1 <;> assumption
