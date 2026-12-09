-- Prove2me | solution 1 for RH1E6S05.part_040_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:01:36.724075+00:00
-- url     : https://prove2.me/submissions/3c4a0cd5-555c-4047-8948-9a47c28b85be

import Definitions.hex_66.hex_c7.Def_RH1E6S05_D040_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0320 : RS5.BandZeros ((24464431089 : ℝ) / 65536) ((24469179160 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0320.s0 RH1E6S05_0320.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0320.s0 RH1E6S05_0320.rest = RH1E6S05_0320.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0320.s0 :: RH1E6S05_0320.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0320.s0.t = ((24464431089 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0320.s0]
  have e1 : RH1E6S05_0320.sL.t = ((24469179160 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0320.sL]
  rw [e0, e1] at h
  exact h

theorem band_0321 : RS5.BandZeros ((24469179160 : ℝ) / 65536) ((24473945876 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0321.s0 RH1E6S05_0321.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0321.s0 RH1E6S05_0321.rest = RH1E6S05_0321.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0321.s0 :: RH1E6S05_0321.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0321.s0.t = ((24469179160 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0321.s0]
  have e1 : RH1E6S05_0321.sL.t = ((24473945876 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0321.sL]
  rw [e0, e1] at h
  exact h

theorem part_040_0 : RS5.BandZeros ((24464431089 : ℝ) / 65536) ((24473945876 : ℝ) / 65536) 254 := by
  have g0 := band_0320
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0321
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24464431089 : ℝ) / 65536) ((24473945876 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_040_0 <;> assumption
