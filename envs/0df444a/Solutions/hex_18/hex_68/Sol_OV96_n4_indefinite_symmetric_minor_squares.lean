-- Prove2me | solution 1 for OV96.n4_indefinite_symmetric_minor_squares
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:18:17.764388+00:00
-- url     : https://prove2.me/submissions/79703dab-79a2-45d3-b908-7443bb11cf04

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_16.hex_e9.Thm_OV96_int_sq_nonneg

open OV96

theorem solution (a b c d e f : Int) :
    -- S_4 classes: (1^4), (2,1^2), (2^2), (3,1), (4)
    (List.zipWith (· + ·) (List.zipWith (· - ·) [2, 0, 2, -1, 0] [3, -1, -1, 0, 1]) [1, -1, 1, 1, -1] =
      [0, 0, 4, 0, -2]) ∧
    (4 * (a * f * (a * f) + b * e * (b * e) + c * d * (c * d))
      - 4 * (a * f * (c * d) + a * f * (b * e) + b * e * (c * d)) =
      2 * ((a * f - c * d) * (a * f - c * d)
        + (a * f - b * e) * (a * f - b * e)
        + (b * e - c * d) * (b * e - c * d))) ∧
    (0 ≤ 4 * (a * f * (a * f) + b * e * (b * e) + c * d * (c * d))
      - 4 * (a * f * (c * d) + a * f * (b * e) + b * e * (c * d))) := by
  let x := a * f; let y := b * e; let z := c * d
  have hid : 4 * (x * x + y * y + z * z) - 4 * (x * z + x * y + y * z) =
      2 * ((x - z) * (x - z) + (x - y) * (x - y) + (y - z) * (y - z)) := by
    have sq : ∀ p q : Int, (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
      intro p q
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : q * p = p * q := Int.mul_comm q p
      omega
    rw [sq x z, sq x y, sq y z]
    omega
  have hnn : 0 ≤ 2 * ((x - z) * (x - z) + (x - y) * (x - y) + (y - z) * (y - z)) := by
    have s1 := int_sq_nonneg (x - z)
    have s2 := int_sq_nonneg (x - y)
    have s3 := int_sq_nonneg (y - z)
    omega
  exact ⟨rfl, hid, by rw [hid]; exact hnn⟩
