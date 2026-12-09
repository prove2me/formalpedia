-- Prove2me | solution 1 for RH1E6S10.part_000_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T16:52:38.214197+00:00
-- url     : https://prove2.me/submissions/20cfe25a-a360-4de6-9a30-6a3bd9e13283

import Definitions.hex_5a.hex_b7.Def_RH1E6S10_D000_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0004 : RS5.BandZeros ((39339863487 : ℝ) / 65536) ((39344432845 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0004.s0 RH1E6S10_0004.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0004.s0 RH1E6S10_0004.rest = RH1E6S10_0004.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0004.s0 :: RH1E6S10_0004.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0004.s0.t = ((39339863487 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0004.s0]
  have e1 : RH1E6S10_0004.sL.t = ((39344432845 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0004.sL]
  rw [e0, e1] at h
  exact h

theorem band_0005 : RS5.BandZeros ((39344432845 : ℝ) / 65536) ((39348975227 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0005.s0 RH1E6S10_0005.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0005.s0 RH1E6S10_0005.rest = RH1E6S10_0005.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0005.s0 :: RH1E6S10_0005.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0005.s0.t = ((39344432845 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0005.s0]
  have e1 : RH1E6S10_0005.sL.t = ((39348975227 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0005.sL]
  rw [e0, e1] at h
  exact h

theorem part_000_2 : RS5.BandZeros ((39339863487 : ℝ) / 65536) ((39348975227 : ℝ) / 65536) 254 := by
  have g0 := band_0004
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0005
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39339863487 : ℝ) / 65536) ((39348975227 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_000_2 <;> assumption
