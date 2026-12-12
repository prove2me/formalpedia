-- Prove2me | solution 1 for SubtractionSolitonCore.phase1_superlinear_c32_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:56:06.806128+00:00
-- url     : https://prove2.me/submissions/bda3d64e-c21e-4347-b864-3a9c03fb5b2f

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_2c.hex_1f.Thm_SubtractionSolitonCore_superlinear_poly_diff_horner

open SubtractionSolitonCore

theorem solution (k : Int) (hk : 5 ≤ k) :
    let c := 2 * k * k - k - 1
    let qP := 2 * k * k * k - k * k - 2 * k - 2
    c * c * c < 2 * qP * qP := by
  have ht : 0 ≤ k - 5 := by omega
  have hkt : k = (k - 5) + 5 := by omega
  dsimp only
  rw [hkt]
  have hexp := superlinear_poly_diff_horner (k - 5)
  have hpos1 : 0 ≤ 92 + (k - 5) * 4 := by omega
  have hpos2 : 0 ≤ 821 + (k - 5) * (92 + (k - 5) * 4) := by
    have := Int.mul_nonneg ht hpos1; omega
  have hpos3 : 0 ≤ 3528 + (k - 5) * (821 + (k - 5) * (92 + (k - 5) * 4)) := by
    have := Int.mul_nonneg ht hpos2; omega
  have hpos4 : 0 ≤ 7224 + (k - 5) * (3528 + (k - 5) * (821 + (k - 5) * (92 + (k - 5) * 4))) := by
    have := Int.mul_nonneg ht hpos3; omega
  have hpos5 : 0 < 5554 + (k - 5) * (7224 + (k - 5) * (3528 + (k - 5) * (821 + (k - 5) * (92 + (k - 5) * 4)))) := by
    have := Int.mul_nonneg ht hpos4; omega
  omega
