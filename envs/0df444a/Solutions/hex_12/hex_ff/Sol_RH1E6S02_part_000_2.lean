-- Prove2me | solution 1 for RH1E6S02.part_000_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:08:14.800936+00:00
-- url     : https://prove2.me/submissions/b38fe96e-388c-484d-8b40-12305eb2239f

import Definitions.hex_26.hex_e8.Def_RH1E6S02_D000_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0004 : RS5.BandZeros ((13127361832 : ℝ) / 65536) ((13132434113 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0004.s0 RH1E6S02_0004.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0004.s0 RH1E6S02_0004.rest = RH1E6S02_0004.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0004.s0 :: RH1E6S02_0004.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0004.s0.t = ((13127361832 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0004.s0]
  have e1 : RH1E6S02_0004.sL.t = ((13132434113 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0004.sL]
  rw [e0, e1] at h
  exact h

theorem band_0005 : RS5.BandZeros ((13132434113 : ℝ) / 65536) ((13137468112 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0005.s0 RH1E6S02_0005.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0005.s0 RH1E6S02_0005.rest = RH1E6S02_0005.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0005.s0 :: RH1E6S02_0005.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0005.s0.t = ((13132434113 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0005.s0]
  have e1 : RH1E6S02_0005.sL.t = ((13137468112 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0005.sL]
  rw [e0, e1] at h
  exact h

theorem part_000_2 : RS5.BandZeros ((13127361832 : ℝ) / 65536) ((13137468112 : ℝ) / 65536) 254 := by
  have g0 := band_0004
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0005
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13127361832 : ℝ) / 65536) ((13137468112 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_000_2 <;> assumption
