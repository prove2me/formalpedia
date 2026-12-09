-- Prove2me | solution 1 for OpenAISunflowersSharpExt.lemma82_majority_winner_200x_sharp_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:08:13.08723+00:00
-- url     : https://prove2.me/submissions/842c68fc-e88e-40f3-a6cf-fa0cf3e0c4c6

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution
    (n m q r0 ty tx : Int)
    (hn : 1 ≤ n) (a0 : Int) (ha0_lo : n + 1 ≤ 2 * a0) (ha0_hi : 2 * a0 ≤ n + 2)
    (hm_ge : 2 * (a0 * a0) ≤ m)
    (hr0_lo : 0 ≤ r0) (hr0_hi : r0 < a0)
    (hdiv : m - 1 = q * a0 + r0)
    (hty : a0 ≤ ty) (htx : tx ≤ a0 - 1) :
    let d := q + 1
    (m - 1 < ty * d) ∧
    (tx * d ≤ m - 1) ∧
    (1 ≤ 2 * (m - 1) - n * d + 1) := by
  intro d
  have ha0_pos : 1 ≤ a0 := by omega
  have hq_ge : 2 * a0 - 1 ≤ q := by
    by_cases hle : 2 * a0 - 1 ≤ q
    · exact hle
    · have hq_le : q ≤ 2 * a0 - 2 := by omega
      have hmul : q * a0 ≤ (2 * a0 - 2) * a0 := Int.mul_le_mul_of_nonneg_right hq_le (by omega)
      have hexp : (2 * a0 - 2) * a0 = 2 * (a0 * a0) - 2 * a0 := by
        rw [Int.sub_mul, Int.mul_assoc 2 a0 a0]
      omega
  have hd_pos : 0 < d := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : a0 * d ≤ ty * d := Int.mul_le_mul_of_nonneg_right hty (by omega)
    have h2 : a0 * d = q * a0 + a0 := by
      change a0 * (q + 1) = q * a0 + a0
      rw [Int.mul_add, Int.mul_one, Int.mul_comm a0 q]
    omega
  · have h1 : tx * d ≤ (a0 - 1) * d := Int.mul_le_mul_of_nonneg_right htx (by omega)
    have h2 : (a0 - 1) * d = q * a0 + a0 - q - 1 := by
      change (a0 - 1) * (q + 1) = q * a0 + a0 - q - 1
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_comm a0 q]; omega
    omega
  · have hn_le : n ≤ 2 * a0 - 1 := by omega
    have h1 : n * d ≤ (2 * a0 - 1) * d := Int.mul_le_mul_of_nonneg_right hn_le (by omega)
    have h2 : (2 * a0 - 1) * d = 2 * (q * a0) + 2 * a0 - q - 1 := by
      change (2 * a0 - 1) * (q + 1) = 2 * (q * a0) + 2 * a0 - q - 1
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul,
          Int.mul_assoc 2 a0 q, Int.mul_comm a0 q]; omega
    omega
