-- Prove2me | solution 1 for CliffordSchurWeyl.thm40_unbalanced_branchB_k2_k3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:37:31.511736+00:00
-- url     : https://prove2.me/submissions/11a76688-d717-4ba9-a438-bef9a3103f8d

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_c2.hex_82.Thm_CliffordSchurWeyl_mul_add_sq
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (p q S x : Int) :
    (2 * (4 * (p * p) + S * S + 4 * (x * x) - 2 * ((2 * p - S) * (2 * p - S)) +
          4 * ((2 * q - 2 * p - S - x) * (2 * q - 2 * p - S - x))) =
     (4 * x - 4 * q + 4 * p + 2 * S) * (4 * x - 4 * q + 4 * p + 2 * S) +
     2 * ((S - 4 * q + 8 * p) * (S - 4 * q + 8 * p)) +
     8 * (-15 * (p * p) + 12 * (p * q) - 2 * (q * q))) ∧
    (49 * (-15 * (p * p) + 12 * (p * q) - 2 * (q * q)) - 19 * (q * q) =
     (3 * q - 7 * p) * (105 * p - 39 * q)) ∧
    (4 * (6 * (p * p) + S * S + 6 * ((2 * q - 2 * p - S) * (2 * q - 2 * p - S)) -
          3 * ((2 * p - S) * (2 * p - S))) - 9 * (q * q) =
     (4 * S - 12 * q + 18 * p) * (4 * S - 12 * q + 18 * p) +
     3 * ((q - 2 * p) * (42 * p - 19 * q))) ∧
    (19 * 8 > 3 * 49 ∧ 19 * 13 < 6 * 42 ∧ 39 * 5 < 2 * 105) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · have hP : (2 * p - S) * (2 * p - S) = 4 * (p * p) - 4 * (p * S) + S * S := by
      rw [mul_sub_sq (2 * p) S]
      have a1 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a2 : 2 * ((2 * p) * S) = 4 * (p * S) := by
        calc 2 * ((2 * p) * S) = (2 * 2) * (p * S) := by ac_rfl
          _ = 4 * (p * S) := rfl
      rw [a1, a2]
    have hL : (2 * q - 2 * p - S - x) * (2 * q - 2 * p - S - x) =
        4 * (q * q) + 4 * (p * p) + S * S + x * x - 8 * (p * q) - 4 * (q * S) - 4 * (q * x) +
        4 * (p * S) + 4 * (p * x) + 2 * (S * x) := by
      rw [mul_sub_sq (2 * q - 2 * p - S) x, mul_sub_sq (2 * q - 2 * p) S, mul_sub_sq (2 * q) (2 * p)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      have a2 : (2 * q) * (2 * p) = 4 * (p * q) := by
        calc (2 * q) * (2 * p) = (2 * 2) * (p * q) := by ac_rfl
          _ = 4 * (p * q) := rfl
      have a3 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a4 : 2 * q * S = 2 * (q * S) := by ac_rfl
      have a5 : 2 * p * S = 2 * (p * S) := by ac_rfl
      have a6 : 2 * q * x = 2 * (q * x) := by ac_rfl
      have a7 : 2 * p * x = 2 * (p * x) := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6, a7]; omega
    have hR1 : (4 * x - 4 * q + 4 * p + 2 * S) * (4 * x - 4 * q + 4 * p + 2 * S) =
        16 * (x * x) + 16 * (q * q) + 16 * (p * p) + 4 * (S * S) - 32 * (q * x) + 32 * (p * x) +
        16 * (S * x) - 32 * (p * q) - 16 * (q * S) + 16 * (p * S) := by
      rw [mul_add_sq (4 * x - 4 * q + 4 * p) (2 * S), mul_add_sq (4 * x - 4 * q) (4 * p),
          mul_sub_sq (4 * x) (4 * q)]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      have a1 : (4 * x) * (4 * x) = 16 * (x * x) := by rw [mul_cp]; rfl
      have a2 : (4 * x) * (4 * q) = 16 * (q * x) := by
        calc (4 * x) * (4 * q) = (4 * 4) * (q * x) := by ac_rfl
          _ = 16 * (q * x) := rfl
      have a3 : (4 * q) * (4 * q) = 16 * (q * q) := by rw [mul_cp]; rfl
      have a4 : (4 * x) * (4 * p) = 16 * (p * x) := by
        calc (4 * x) * (4 * p) = (4 * 4) * (p * x) := by ac_rfl
          _ = 16 * (p * x) := rfl
      have a5 : (4 * q) * (4 * p) = 16 * (p * q) := by
        calc (4 * q) * (4 * p) = (4 * 4) * (p * q) := by ac_rfl
          _ = 16 * (p * q) := rfl
      have a6 : (4 * p) * (4 * p) = 16 * (p * p) := by rw [mul_cp]; rfl
      have a7 : (4 * x) * (2 * S) = 8 * (S * x) := by
        calc (4 * x) * (2 * S) = (4 * 2) * (S * x) := by ac_rfl
          _ = 8 * (S * x) := rfl
      have a8 : (4 * q) * (2 * S) = 8 * (q * S) := by rw [mul_cp]; rfl
      have a9 : (4 * p) * (2 * S) = 8 * (p * S) := by rw [mul_cp]; rfl
      have a10 : (2 * S) * (2 * S) = 4 * (S * S) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]; omega
    have hR2 : (S - 4 * q + 8 * p) * (S - 4 * q + 8 * p) =
        S * S + 16 * (q * q) + 64 * (p * p) - 8 * (q * S) + 16 * (p * S) - 64 * (p * q) := by
      rw [mul_add_sq (S - 4 * q) (8 * p), mul_sub_sq S (4 * q)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : S * (4 * q) = 4 * (q * S) := by ac_rfl
      have a2 : (4 * q) * (4 * q) = 16 * (q * q) := by rw [mul_cp]; rfl
      have a3 : S * (8 * p) = 8 * (p * S) := by ac_rfl
      have a4 : (4 * q) * (8 * p) = 32 * (p * q) := by
        calc (4 * q) * (8 * p) = (4 * 8) * (p * q) := by ac_rfl
          _ = 32 * (p * q) := rfl
      have a5 : (8 * p) * (8 * p) = 64 * (p * p) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5]; omega
    rw [hP, hL, hR1, hR2]; omega
  · simp only [Int.sub_mul, Int.mul_sub]
    have c1 : (3 * q) * (105 * p) = 315 * (p * q) := by
      calc (3 * q) * (105 * p) = (3 * 105) * (p * q) := by ac_rfl
        _ = 315 * (p * q) := rfl
    have c2 : (3 * q) * (39 * q) = 117 * (q * q) := by rw [mul_cp]; rfl
    have c3 : (7 * p) * (105 * p) = 735 * (p * p) := by rw [mul_cp]; rfl
    have c4 : (7 * p) * (39 * q) = 273 * (p * q) := by rw [mul_cp]; rfl
    rw [c1, c2, c3, c4]; omega
  · have hP : (2 * p - S) * (2 * p - S) = 4 * (p * p) - 4 * (p * S) + S * S := by
      rw [mul_sub_sq (2 * p) S]
      have a1 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a2 : 2 * ((2 * p) * S) = 4 * (p * S) := by
        calc 2 * ((2 * p) * S) = (2 * 2) * (p * S) := by ac_rfl
          _ = 4 * (p * S) := rfl
      rw [a1, a2]
    have hL : (2 * q - 2 * p - S) * (2 * q - 2 * p - S) =
        4 * (q * q) + 4 * (p * p) + S * S - 8 * (p * q) - 4 * (q * S) + 4 * (p * S) := by
      rw [mul_sub_sq (2 * q - 2 * p) S, mul_sub_sq (2 * q) (2 * p)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
      have a2 : (2 * q) * (2 * p) = 4 * (p * q) := by
        calc (2 * q) * (2 * p) = (2 * 2) * (p * q) := by ac_rfl
          _ = 4 * (p * q) := rfl
      have a3 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_cp]; rfl
      have a4 : 2 * q * S = 2 * (q * S) := by ac_rfl
      have a5 : 2 * p * S = 2 * (p * S) := by ac_rfl
      rw [a1, a2, a3, a4, a5]; omega
    have hR1 : (4 * S - 12 * q + 18 * p) * (4 * S - 12 * q + 18 * p) =
        16 * (S * S) + 144 * (q * q) + 324 * (p * p) - 96 * (q * S) + 144 * (p * S) - 432 * (p * q) := by
      rw [mul_add_sq (4 * S - 12 * q) (18 * p), mul_sub_sq (4 * S) (12 * q)]
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : (4 * S) * (4 * S) = 16 * (S * S) := by rw [mul_cp]; rfl
      have a2 : (4 * S) * (12 * q) = 48 * (q * S) := by
        calc (4 * S) * (12 * q) = (4 * 12) * (q * S) := by ac_rfl
          _ = 48 * (q * S) := rfl
      have a3 : (12 * q) * (12 * q) = 144 * (q * q) := by rw [mul_cp]; rfl
      have a4 : (4 * S) * (18 * p) = 72 * (p * S) := by
        calc (4 * S) * (18 * p) = (4 * 18) * (p * S) := by ac_rfl
          _ = 72 * (p * S) := rfl
      have a5 : (12 * q) * (18 * p) = 216 * (p * q) := by
        calc (12 * q) * (18 * p) = (12 * 18) * (p * q) := by ac_rfl
          _ = 216 * (p * q) := rfl
      have a6 : (18 * p) * (18 * p) = 324 * (p * p) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5, a6]; omega
    have hR2 : (q - 2 * p) * (42 * p - 19 * q) = 80 * (p * q) - 19 * (q * q) - 84 * (p * p) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : q * (42 * p) = 42 * (p * q) := by ac_rfl
      have a2 : q * (19 * q) = 19 * (q * q) := by ac_rfl
      have a3 : (2 * p) * (42 * p) = 84 * (p * p) := by rw [mul_cp]; rfl
      have a4 : (2 * p) * (19 * q) = 38 * (p * q) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4]; omega
    rw [hP, hL, hR1, hR2]; omega
