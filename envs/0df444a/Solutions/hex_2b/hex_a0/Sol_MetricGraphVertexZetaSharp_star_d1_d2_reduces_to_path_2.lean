-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.star_d1_d2_reduces_to_path
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:28:54.637244+00:00
-- url     : https://prove2.me/submissions/f6d23d54-1771-4b20-a14d-ad637540fec2

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (k : Int) :
    (1 * k * (k + 1) * (1 * k + 2) = (k * k + 2 * k) * (k + 1)) ∧
    (2 * k * (k + 1) * (4 * k + 2) = (4 * k * k + 4 * k) * (2 * k + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Int.one_mul, Int.mul_right_comm k (k + 1) (k + 2)]
    have h : k * (k + 2) = k * k + 2 * k := by
      rw [Int.mul_add, Int.mul_comm k 2]
    rw [h]
  · have h : 4 * k + 2 = 2 * (2 * k + 1) := by omega
    rw [h]
    have a : 2 * k * (k + 1) * (2 * (2 * k + 1)) = (4 * k * (k + 1)) * (2 * k + 1) := by
      calc 2 * k * (k + 1) * (2 * (2 * k + 1))
          = 2 * (2 * k * (k + 1)) * (2 * k + 1) := by
            rw [Int.mul_left_comm (2 * k * (k + 1)) 2 (2 * k + 1), ← Int.mul_assoc]
      _ = (4 * k * (k + 1)) * (2 * k + 1) := by
            have b : 2 * (2 * k * (k + 1)) = 4 * k * (k + 1) := by
              rw [← Int.mul_assoc 2 (2 * k) (k + 1), ← Int.mul_assoc 2 2 k]; rfl
            rw [b]
    rw [a]
    have c : 4 * k * (k + 1) = 4 * k * k + 4 * k := by
      rw [Int.mul_add, Int.mul_one]
    rw [c]
