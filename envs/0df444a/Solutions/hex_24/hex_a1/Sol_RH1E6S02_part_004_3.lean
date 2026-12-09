-- Prove2me | solution 1 for RH1E6S02.part_004_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:17:50.984557+00:00
-- url     : https://prove2.me/submissions/2068f255-da2a-47b3-8be3-075dbac01ecd

import Definitions.hex_75.hex_73.Def_RH1E6S02_D004_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0038 : RS5.BandZeros ((13298729122 : ℝ) / 65536) ((13303784618 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0038.s0 RH1E6S02_0038.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0038.s0 RH1E6S02_0038.rest = RH1E6S02_0038.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0038.s0 :: RH1E6S02_0038.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0038.s0.t = ((13298729122 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0038.s0]
  have e1 : RH1E6S02_0038.sL.t = ((13303784618 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0038.sL]
  rw [e0, e1] at h
  exact h

theorem band_0039 : RS5.BandZeros ((13303784618 : ℝ) / 65536) ((13308802318 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0039.s0 RH1E6S02_0039.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0039.s0 RH1E6S02_0039.rest = RH1E6S02_0039.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0039.s0 :: RH1E6S02_0039.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0039.s0.t = ((13303784618 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0039.s0]
  have e1 : RH1E6S02_0039.sL.t = ((13308802318 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0039.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_3 : RS5.BandZeros ((13298729122 : ℝ) / 65536) ((13308802318 : ℝ) / 65536) 254 := by
  have g0 := band_0038
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0039
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13298729122 : ℝ) / 65536) ((13308802318 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_004_3 <;> assumption
