-- Prove2me | solution 1 for Immanant3CycleRG.total_factor_deviation_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:02:17.959126+00:00
-- url     : https://prove2.me/submissions/8298283b-740e-427d-abea-5cc4edbf4075

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (w S : Int) (hw : 1 ≤ w) (hS : 16 * w * w ≤ S) :
    24 * w * w + 2 * w * (w - 1) * S + 4 * w * w ≤ 4 * w * w * S ∧
    2 * (4 * w * w) ≤ S := by
  have hw2 : 1 ≤ w * w := Int.mul_le_mul hw hw (by decide) (by omega)
  have hS_pos : 16 ≤ S := by
    have h1 : 16 * (1 : Int) ≤ 16 * (w * w) := Int.mul_le_mul_of_nonneg_left hw2 (by decide)
    have h2 : 16 * w * w = 16 * (w * w) := Int.mul_assoc 16 w w
    omega
  refine ⟨?_, ?_⟩
  · -- Prove 28*w^2 + 2*w*(w-1)*S <= 4*w^2*S  <=>  28*w^2 <= 2*w^2*S + 2*w*S
    have hexp : 2 * w * (w - 1) * S = 2 * w * w * S - 2 * w * S := by
      rw [Int.mul_sub (2 * w) w 1, Int.mul_one, Int.sub_mul]
    have h28 : 28 * w * w ≤ 2 * w * w * S := by
      have h1 : 28 ≤ 2 * S := by omega
      have h2 : 28 * (w * w) ≤ (2 * S) * (w * w) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      have hl : 28 * w * w = 28 * (w * w) := Int.mul_assoc 28 w w
      have hr : 2 * w * w * S = (2 * S) * (w * w) := by
        rw [Int.mul_assoc 2 w w, Int.mul_comm (2 * (w * w)) S, ← Int.mul_assoc S 2 (w * w),
            Int.mul_comm S 2]
      omega
    have h2wS_nn : 0 ≤ 2 * w * S := Int.mul_nonneg (by omega) (by omega)
    have h24_4 : 24 * w * w + 4 * w * w = 28 * w * w := by
      rw [Int.mul_assoc 24 w w, Int.mul_assoc 4 w w, Int.mul_assoc 28 w w]
      omega
    have h4wS : 4 * w * w * S = 2 * w * w * S + 2 * w * w * S := by
      rw [Int.mul_assoc 4 w w, Int.mul_assoc 2 w w,
          Int.mul_assoc 4 (w * w) S, Int.mul_assoc 2 (w * w) S]
      omega
    omega
  · have h1 : 2 * (4 * w * w) = 8 * (w * w) := by
      rw [Int.mul_assoc 4 w w, ← Int.mul_assoc 2 4 (w * w)]; rfl
    have h2 : 16 * w * w = 16 * (w * w) := Int.mul_assoc 16 w w
    omega
