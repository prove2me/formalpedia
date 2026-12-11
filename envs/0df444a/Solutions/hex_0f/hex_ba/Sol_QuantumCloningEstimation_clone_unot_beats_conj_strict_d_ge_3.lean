-- Prove2me | solution 1 for QuantumCloningEstimation.clone_unot_beats_conj_strict_d_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:16:23.832268+00:00
-- url     : https://prove2.me/submissions/b3ecf8d9-639a-4825-8fe9-bdd6f58b58b6

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d w1 w2 : Int)
    (hd : 3 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    ((2 * (w1 + d * w2) + d * (w1 - w2)) - (2 * (w1 + w2) + w1 * d) = (d - 2) * w2) ∧
    (0 < (d - 2) * w2) ∧
    ((d * d * (w1 + w2) * (w1 + w2) - 4 * w1 * w2) - ((w1 * d) * (w1 * d) + 4 * w2 * (w1 + w2))
      = (d * d - 4) * w2 * w2 + 2 * (d * d - 4) * w1 * w2) ∧
    (0 < (d * d - 4) * w2 * w2 + 2 * (d * d - 4) * w1 * w2) := by
  have hd2_ge9 : 9 ≤ d * d := by
    have : 0 ≤ (d - 3) * (d + 3) := Int.mul_nonneg (by omega) (by omega)
    have : d * d - 9 = (d - 3) * (d + 3) := by grind
    omega
  have hlin : 0 < (d - 2) * w2 := mul_pos_int (by omega) hw2
  have ht1 : 0 < (d * d - 4) * w2 * w2 := mul_pos_int (mul_pos_int (by omega) hw2) hw2
  have ht2 : 0 < 2 * (d * d - 4) * w1 * w2 :=
    mul_pos_int (mul_pos_int (by omega) hw1) hw2
  exact ⟨by grind, hlin, by grind, by omega⟩
