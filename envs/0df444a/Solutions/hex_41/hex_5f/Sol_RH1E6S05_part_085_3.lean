-- Prove2me | solution 1 for RH1E6S05.part_085_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:10:12.952704+00:00
-- url     : https://prove2.me/submissions/1b7c344c-9f1d-4928-9590-77a3a6e968c3

import Definitions.hex_eb.hex_aa.Def_RH1E6S05_D085_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0686 : RS5.BandZeros ((26200194075 : ℝ) / 65536) ((26204912724 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0686.s0 RH1E6S05_0686.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0686.s0 RH1E6S05_0686.rest = RH1E6S05_0686.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0686.s0 :: RH1E6S05_0686.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0686.s0.t = ((26200194075 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0686.s0]
  have e1 : RH1E6S05_0686.sL.t = ((26204912724 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0686.sL]
  rw [e0, e1] at h
  exact h

theorem band_0687 : RS5.BandZeros ((26204912724 : ℝ) / 65536) ((26209659216 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0687.s0 RH1E6S05_0687.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0687.s0 RH1E6S05_0687.rest = RH1E6S05_0687.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0687.s0 :: RH1E6S05_0687.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0687.s0.t = ((26204912724 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0687.s0]
  have e1 : RH1E6S05_0687.sL.t = ((26209659216 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0687.sL]
  rw [e0, e1] at h
  exact h

theorem part_085_3 : RS5.BandZeros ((26200194075 : ℝ) / 65536) ((26209659216 : ℝ) / 65536) 254 := by
  have g0 := band_0686
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0687
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((26200194075 : ℝ) / 65536) ((26209659216 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_085_3 <;> assumption
