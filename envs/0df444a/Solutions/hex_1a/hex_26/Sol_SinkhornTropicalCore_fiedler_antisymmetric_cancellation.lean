-- Prove2me | solution 1 for SinkhornTropicalCore.fiedler_antisymmetric_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:11:56.973837+00:00
-- url     : https://prove2.me/submissions/a8a1fe83-eb5a-4439-b2ba-beb4dbf3d74b

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (v1 vn δ normSq n : Int) (hanti : vn = -v1) :
    δ * (v1 * v1 - vn * vn) = 0 ∧
    (normSq + n * δ * (v1 * v1 - vn * vn) - n * (δ * (v1 - vn)) * (δ * (v1 - vn)) =
      normSq - 4 * n * (δ * δ) * (v1 * v1)) := by
  have hsq : vn * vn = v1 * v1 := by
    rw [hanti, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hdiff : v1 - vn = 2 * v1 := by rw [hanti]; omega
  constructor
  · rw [hsq]; simp
  · rw [hsq, hdiff]
    have hzero : n * δ * (v1 * v1 - v1 * v1) = 0 := by simp
    rw [hzero, Int.add_zero]
    have hterm : n * (δ * (2 * v1)) * (δ * (2 * v1)) = 4 * n * (δ * δ) * (v1 * v1) := by
      have ha : (δ * (2 * v1)) * (δ * (2 * v1)) = 4 * (δ * δ) * (v1 * v1) := by
        have hb : δ * (2 * v1) = 2 * (δ * v1) := by rw [Int.mul_left_comm]
        rw [hb]
        have hc : 2 * (δ * v1) * (2 * (δ * v1)) = 4 * ((δ * v1) * (δ * v1)) := by
          rw [Int.mul_assoc 2 (δ * v1) (2 * (δ * v1)),
              Int.mul_left_comm (δ * v1) 2 (δ * v1),
              ← Int.mul_assoc 2 2 ((δ * v1) * (δ * v1))]
          rfl
        have hd : (δ * v1) * (δ * v1) = (δ * δ) * (v1 * v1) := by
          rw [Int.mul_assoc δ v1 (δ * v1), Int.mul_left_comm v1 δ v1, ← Int.mul_assoc δ δ (v1 * v1)]
        rw [hc, hd, Int.mul_assoc 4 (δ * δ) (v1 * v1)]
      rw [Int.mul_assoc n (δ * (2 * v1)) (δ * (2 * v1)), ha,
          ← Int.mul_assoc n (4 * (δ * δ)) (v1 * v1),
          Int.mul_left_comm n 4 (δ * δ),
          ← Int.mul_assoc 4 n (δ * δ)]
    rw [hterm]
