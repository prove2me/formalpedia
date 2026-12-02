-- Prove2me | solution 1 for LL_ZetaWire1201.zeta_right_strip_ne_zero_fourteen_height_far
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-01T21:39:56.17503+00:00
-- url     : https://prove2.me/submissions/da3d2ed1-17e9-4a8e-a96a-a0d7e2e22e02

import Mathlib
import Theorems.hex_bd.hex_06.Thm_RHHeight1000_verified_height_bulk

open Complex

theorem solution {ρ : ℂ} (h0 : 3 / 5 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 14 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hi : |ρ.im| ≤ 1000 := by
    rw [abs_of_pos (by linarith : 0 < ρ.im)]
    linarith
  have hline := RHHeight1000.verified_height_bulk ρ hz (by linarith) (by linarith) hi
  linarith
