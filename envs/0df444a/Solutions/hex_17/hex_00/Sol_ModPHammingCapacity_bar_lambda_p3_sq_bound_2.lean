-- Prove2me | solution 2 for ModPHammingCapacity.bar_lambda_p3_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:57:01.148694+00:00
-- url     : https://prove2.me/submissions/c8dd9071-87eb-4d3c-9b04-d12b98da7444

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_90.hex_9d.Thm_ModPHammingCapacity_three_dvd_zwTrace_one_minus
import Theorems.hex_2e.hex_7b.Thm_ModPHammingCapacity_zwNorm_mul
import Theorems.hex_e5.hex_19.Thm_ModPHammingCapacity_zwNorm_pow
import Theorems.hex_93.hex_6b.Thm_ModPHammingCapacity_zwTrace_sq_le_four_mul_norm

open ModPHammingCapacity

theorem solution (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    9 * (barLambdaP3 n k * barLambdaP3 n k) ≤ 4 * ((3 ^ n : Nat) : Int) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let z := zwMul (zwPow (1, 1) (n - (k' + 1))) (zwPow (1, -1) (k' + 1))
  have hz_eq : z = zwMul (zwMul (zwPow (1, 1) (n - (k' + 1))) (zwPow (1, -1) k')) (1, -1) := by
    simp only [z, zwPow]
    have hzw_assoc : ∀ u v w : Int × Int, zwMul (zwMul u v) w = zwMul u (zwMul v w) := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
      simp only [zwMul]
      apply Prod.ext
      · simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
      · simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
    exact (hzw_assoc _ _ _).symm
  have hdvd3 : 3 ∣ zwTrace z := by
    rw [hz_eq]; exact three_dvd_zwTrace_one_minus _
  have hneg_dvd3 : 3 ∣ (-zwTrace z) := Int.dvd_neg.mpr hdvd3
  have h3l : 3 * barLambdaP3 n (k' + 1) = -zwTrace z :=
    Int.mul_ediv_cancel' hneg_dvd3
  have h9sq : 9 * (barLambdaP3 n (k' + 1) * barLambdaP3 n (k' + 1)) = zwTrace z * zwTrace z := by
    have h1 : (3 * barLambdaP3 n (k' + 1)) * (3 * barLambdaP3 n (k' + 1)) =
              9 * (barLambdaP3 n (k' + 1) * barLambdaP3 n (k' + 1)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (barLambdaP3 n (k' + 1)) 3, ← Int.mul_assoc]; rfl
    rw [← h1, h3l, Int.neg_mul_neg]
  rw [h9sq]
  have hnorm_z : zwNorm z = ((3 ^ (k' + 1) : Nat) : Int) := by
    simp only [z, zwNorm_mul, zwNorm_pow]
    have hn1 : zwNorm (1, 1) = 1 := rfl
    have hn2 : zwNorm (1, -1) = 3 := rfl
    rw [hn1, hn2, Int.one_pow, Int.one_mul]
    exact_mod_cast (rfl : (3 : Nat) ^ (k' + 1) = 3 ^ (k' + 1))
  have hle_tr : zwTrace z * zwTrace z ≤ 4 * ((3 ^ (k' + 1) : Nat) : Int) := by
    rw [← hnorm_z]; exact zwTrace_sq_le_four_mul_norm z
  have hpow_le : (3 : Nat) ^ (k' + 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hpow_le_int : ((3 ^ (k' + 1) : Nat) : Int) ≤ ((3 ^ n : Nat) : Int) := by exact_mod_cast hpow_le
  omega
