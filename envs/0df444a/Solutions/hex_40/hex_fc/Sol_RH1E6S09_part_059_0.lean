-- Prove2me | solution 1 for RH1E6S09.part_059_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:16:35.353921+00:00
-- url     : https://prove2.me/submissions/23fa22ce-c0bd-4ff7-b040-ab360874ff2b

import Definitions.hex_f3.hex_5f.Def_RH1E6S09_D059_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0472 : RS5.BandZeros ((38208243096 : ℝ) / 65536) ((38212819281 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0472.s0 RH1E6S09_0472.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0472.s0 RH1E6S09_0472.rest = RH1E6S09_0472.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0472.s0 :: RH1E6S09_0472.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0472.s0.t = ((38208243096 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0472.s0]
  have e1 : RH1E6S09_0472.sL.t = ((38212819281 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0472.sL]
  rw [e0, e1] at h
  exact h

theorem band_0473 : RS5.BandZeros ((38212819281 : ℝ) / 65536) ((38217381150 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0473.s0 RH1E6S09_0473.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0473.s0 RH1E6S09_0473.rest = RH1E6S09_0473.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0473.s0 :: RH1E6S09_0473.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0473.s0.t = ((38212819281 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0473.s0]
  have e1 : RH1E6S09_0473.sL.t = ((38217381150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0473.sL]
  rw [e0, e1] at h
  exact h

theorem part_059_0 : RS5.BandZeros ((38208243096 : ℝ) / 65536) ((38217381150 : ℝ) / 65536) 254 := by
  have g0 := band_0472
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0473
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38208243096 : ℝ) / 65536) ((38217381150 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_059_0 <;> assumption
