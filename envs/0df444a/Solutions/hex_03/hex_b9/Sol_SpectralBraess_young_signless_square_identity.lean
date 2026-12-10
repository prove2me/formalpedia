-- Prove2me | solution 1 for SpectralBraess.young_signless_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:04:49.79221+00:00
-- url     : https://prove2.me/submissions/6b5061e7-4bef-493c-8c60-8fc41618bfdd

import Theorems.hex_62.hex_8b.Thm_SpectralBraess_young_laplacian_square_identity

open SpectralBraess

theorem solution (x y p q : Int) :
    p * (p + q) * ((x + y) * (x + y)) + q * (2 * p + q) * (x * x) - p * q * (x * x + y * y) =
    ((p + q) * x + p * y) * ((p + q) * x + p * y) := by
  have h := young_laplacian_square_identity x (-y) p q
  have h1 : x - -y = x + y := by omega
  have h2 : (-y) * (-y) = y * y := Int.neg_mul_neg y y
  have h3 : (p + q) * x - p * (-y) = (p + q) * x + p * y := by
    rw [Int.mul_neg]; omega
  rw [h1, h2, h3] at h
  exact h
