-- Prove2me | solution 1 for RH1E6S06.part_037_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:46:24.515387+00:00
-- url     : https://prove2.me/submissions/dc18ce84-b20b-4faa-b59c-1095e4f98144

import Definitions.hex_d7.hex_47.Def_RH1E6S06_D037_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0296 : RS5.BandZeros ((27610520520 : ℝ) / 65536) ((27615244699 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0296.s0 RH1E6S06_0296.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0296.s0 RH1E6S06_0296.rest = RH1E6S06_0296.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0296.s0 :: RH1E6S06_0296.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0296.s0.t = ((27610520520 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0296.s0]
  have e1 : RH1E6S06_0296.sL.t = ((27615244699 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0296.sL]
  rw [e0, e1] at h
  exact h

theorem band_0297 : RS5.BandZeros ((27615244699 : ℝ) / 65536) ((27619927018 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0297.s0 RH1E6S06_0297.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0297.s0 RH1E6S06_0297.rest = RH1E6S06_0297.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0297.s0 :: RH1E6S06_0297.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0297.s0.t = ((27615244699 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0297.s0]
  have e1 : RH1E6S06_0297.sL.t = ((27619927018 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0297.sL]
  rw [e0, e1] at h
  exact h

theorem part_037_0 : RS5.BandZeros ((27610520520 : ℝ) / 65536) ((27619927018 : ℝ) / 65536) 254 := by
  have g0 := band_0296
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0297
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27610520520 : ℝ) / 65536) ((27619927018 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_037_0 <;> assumption
