-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.dipole_d2_reduces_to_cycle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:28:04.819335+00:00
-- url     : https://prove2.me/submissions/3800e7da-9527-462b-97e0-61ebe908faaa

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (k : Int) :
    (8 * (k * k * k) - 2 * k) = (4 * (k * k) - 1) * (2 * k) := by
  rw [Int.sub_mul, Int.one_mul]
  have h : 4 * (k * k) * (2 * k) = 8 * (k * k * k) := by
    calc 4 * (k * k) * (2 * k) = 4 * ((k * k) * (2 * k)) := Int.mul_assoc _ _ _
    _ = 4 * (2 * (k * k * k)) := by rw [Int.mul_left_comm (k * k) 2 k, Int.mul_assoc k k k]
    _ = 8 * (k * k * k) := by rw [← Int.mul_assoc]; rfl
  omega
