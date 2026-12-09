-- Prove2me | solution 1 for RH1E6S03.part_080_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:13:43.022322+00:00
-- url     : https://prove2.me/submissions/0201316d-28b4-470f-97a4-024c1464e51b

import Definitions.hex_ac.hex_66.Def_RH1E6S03_D080_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0640 : RS5.BandZeros ((19517393910 : ℝ) / 65536) ((19522260721 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0640.s0 RH1E6S03_0640.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0640.s0 RH1E6S03_0640.rest = RH1E6S03_0640.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0640.s0 :: RH1E6S03_0640.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0640.s0.t = ((19517393910 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0640.s0]
  have e1 : RH1E6S03_0640.sL.t = ((19522260721 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0640.sL]
  rw [e0, e1] at h
  exact h

theorem band_0641 : RS5.BandZeros ((19522260721 : ℝ) / 65536) ((19527117858 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0641.s0 RH1E6S03_0641.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0641.s0 RH1E6S03_0641.rest = RH1E6S03_0641.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0641.s0 :: RH1E6S03_0641.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0641.s0.t = ((19522260721 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0641.s0]
  have e1 : RH1E6S03_0641.sL.t = ((19527117858 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0641.sL]
  rw [e0, e1] at h
  exact h

theorem part_080_0 : RS5.BandZeros ((19517393910 : ℝ) / 65536) ((19527117858 : ℝ) / 65536) 254 := by
  have g0 := band_0640
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0641
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19517393910 : ℝ) / 65536) ((19527117858 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_080_0 <;> assumption
