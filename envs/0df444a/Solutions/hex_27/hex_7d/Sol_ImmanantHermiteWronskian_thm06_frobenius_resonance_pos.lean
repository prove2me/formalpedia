-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm06_frobenius_resonance_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:33:27.139106+00:00
-- url     : https://prove2.me/submissions/780f8541-bd68-443d-8be4-a74ed9d179c2

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG
import Theorems.hex_26.hex_8d.Thm_ImmanantHermiteWronskian_thm04_frobenius_alpha_pos

open ImmanantHermiteWronskian

theorem solution (d : Nat) (hd : 1 ≤ d) :
    0 < (frobAlpha d (d - 1)).num * (frobBeta d (d - 1)).den +
        (frobBeta d (d - 1)).num * (frobAlpha d (d - 1)).den := by
  have ha : 0 < (frobAlpha d (d - 1)).num := thm04_frobenius_alpha_pos d (d - 1)
  have hbd : 0 < (frobBeta d (d - 1)).den := (frobBeta d (d - 1)).den_pos
  have hterm : 0 < (frobAlpha d (d - 1)).num * (frobBeta d (d - 1)).den := Nat.mul_pos ha hbd
  have _ := hd
  omega
