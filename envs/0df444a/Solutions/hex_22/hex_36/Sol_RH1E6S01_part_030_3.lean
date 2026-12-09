-- Prove2me | solution 1 for RH1E6S01.part_030_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:24:31.61135+00:00
-- url     : https://prove2.me/submissions/f875a1e8-dcfd-469b-9a58-64caa3a59a2b

import Definitions.hex_d3.hex_08.Def_RH1E6S01_D030_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0246 : RS5.BandZeros ((11098795709 : ℝ) / 65536) ((11103931743 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0246.s0 RH1E6S01_0246.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0246.s0 RH1E6S01_0246.rest = RH1E6S01_0246.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0246.s0 :: RH1E6S01_0246.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0246.s0.t = ((11098795709 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0246.s0]
  have e1 : RH1E6S01_0246.sL.t = ((11103931743 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0246.sL]
  rw [e0, e1] at h
  exact h

theorem band_0247 : RS5.BandZeros ((11103931743 : ℝ) / 65536) ((11109047366 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0247.s0 RH1E6S01_0247.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0247.s0 RH1E6S01_0247.rest = RH1E6S01_0247.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0247.s0 :: RH1E6S01_0247.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0247.s0.t = ((11103931743 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0247.s0]
  have e1 : RH1E6S01_0247.sL.t = ((11109047366 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0247.sL]
  rw [e0, e1] at h
  exact h

theorem part_030_3 : RS5.BandZeros ((11098795709 : ℝ) / 65536) ((11109047366 : ℝ) / 65536) 254 := by
  have g0 := band_0246
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0247
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11098795709 : ℝ) / 65536) ((11109047366 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_030_3 <;> assumption
