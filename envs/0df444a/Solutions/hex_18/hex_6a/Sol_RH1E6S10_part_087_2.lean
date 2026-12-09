-- Prove2me | solution 1 for RH1E6S10.part_087_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:55:22.372033+00:00
-- url     : https://prove2.me/submissions/b943aba7-c744-4ec7-afd1-68cf7b72d664

import Definitions.hex_49.hex_a0.Def_RH1E6S10_D087_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0700 : RS5.BandZeros ((42503109782 : ℝ) / 65536) ((42507621781 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0700.s0 RH1E6S10_0700.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0700.s0 RH1E6S10_0700.rest = RH1E6S10_0700.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0700.s0 :: RH1E6S10_0700.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0700.s0.t = ((42503109782 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0700.s0]
  have e1 : RH1E6S10_0700.sL.t = ((42507621781 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0700.sL]
  rw [e0, e1] at h
  exact h

theorem band_0701 : RS5.BandZeros ((42507621781 : ℝ) / 65536) ((42512169407 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0701.s0 RH1E6S10_0701.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0701.s0 RH1E6S10_0701.rest = RH1E6S10_0701.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0701.s0 :: RH1E6S10_0701.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0701.s0.t = ((42507621781 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0701.s0]
  have e1 : RH1E6S10_0701.sL.t = ((42512169407 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0701.sL]
  rw [e0, e1] at h
  exact h

theorem part_087_2 : RS5.BandZeros ((42503109782 : ℝ) / 65536) ((42512169407 : ℝ) / 65536) 254 := by
  have g0 := band_0700
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0701
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42503109782 : ℝ) / 65536) ((42512169407 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_087_2 <;> assumption
