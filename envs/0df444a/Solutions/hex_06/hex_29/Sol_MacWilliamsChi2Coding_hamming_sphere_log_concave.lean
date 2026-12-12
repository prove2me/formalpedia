-- Prove2me | solution 1 for MacWilliamsChi2Coding.hamming_sphere_log_concave
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:38:00.148018+00:00
-- url     : https://prove2.me/submissions/c57660a0-37b3-41ab-b36a-36cf1bb72cd0

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_a8.hex_b9.Thm_MacWilliamsChi2Coding_choose_log_concave

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n q j : Nat) (hj : 1 ≤ j) (hjn : j < n) :
    hammingSphere n q (j - 1) * hammingSphere n q (j + 1) ≤
    hammingSphere n q j * hammingSphere n q j := by
  simp only [hammingSphere]
  have hpow : (q - 1) ^ (j - 1) * (q - 1) ^ (j + 1) = (q - 1) ^ j * (q - 1) ^ j := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have : (j - 1) + (j + 1) = j + j := by omega
    rw [this]
  have hlc := choose_log_concave n j hj hjn
  have hL : choose n (j - 1) * (q - 1) ^ (j - 1) * (choose n (j + 1) * (q - 1) ^ (j + 1)) =
      (choose n (j - 1) * choose n (j + 1)) * ((q - 1) ^ (j - 1) * (q - 1) ^ (j + 1)) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc ((q - 1) ^ (j - 1)) (choose n (j + 1)),
        Nat.mul_comm ((q - 1) ^ (j - 1)) (choose n (j + 1)),
        Nat.mul_assoc (choose n (j + 1)), ← Nat.mul_assoc (choose n (j - 1))]
  have hR : choose n j * (q - 1) ^ j * (choose n j * (q - 1) ^ j) =
      (choose n j * choose n j) * ((q - 1) ^ j * (q - 1) ^ j) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc ((q - 1) ^ j) (choose n j),
        Nat.mul_comm ((q - 1) ^ j) (choose n j),
        Nat.mul_assoc (choose n j), ← Nat.mul_assoc (choose n j)]
  rw [hL, hR, hpow]
  exact Nat.mul_le_mul_right _ hlc
