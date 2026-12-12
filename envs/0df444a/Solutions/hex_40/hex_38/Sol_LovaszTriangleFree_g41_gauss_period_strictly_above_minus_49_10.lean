-- Prove2me | solution 1 for LovaszTriangleFree.g41_gauss_period_strictly_above_minus_49_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:42:55.159235+00:00
-- url     : https://prove2.me/submissions/3b83f458-91ff-46be-9efe-56aec66b7f21

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
import Theorems.hex_bc.hex_d7.Thm_LovaszTriangleFree_int_sq_nonneg

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (p q s : Int) (hq : 0 < q) (hs : 0 ≤ s)
    (hrel : 10 * p = -(49 * q + s)) :
    0 < 10000 * (p * p * p * p + p * p * p * q - 15 * p * p * q * q +
                 18 * p * q * q * q - 4 * q * q * q * q) := by
  have hfin :
      10000 * (p * p * p * p + p * p * p * q - 15 * p * p * q * q +
               18 * p * q * q * q - 4 * q * q * q * q) =
      s * s * s * s + 186 * (q * s * s * s) + 11436 * (q * q * s * s) +
      233566 * (q * q * q * s) + 64811 * (q * q * q * q) := by
    grind
  rw [hfin]
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq3 : 0 < q * q * q := Int.mul_pos hq2 hq
  have hq4 : 0 < q * q * q * q := Int.mul_pos hq3 hq
  have hs2 : 0 ≤ s * s := int_sq_nonneg s
  have hs3 : 0 ≤ s * s * s := Int.mul_nonneg hs2 hs
  have hs4 : 0 ≤ s * s * s * s := Int.mul_nonneg hs3 hs
  have hqs3 : 0 ≤ q * s * s * s := by
    have : q * s * s * s = q * (s * s * s) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) hs3
  have hq2s2 : 0 ≤ q * q * s * s := by
    have : q * q * s * s = (q * q) * (s * s) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) hs2
  have hq3s : 0 ≤ q * q * q * s := Int.mul_nonneg (by omega) hs
  omega
