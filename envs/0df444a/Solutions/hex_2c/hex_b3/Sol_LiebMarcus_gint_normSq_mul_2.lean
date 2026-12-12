-- Prove2me | solution 2 for LiebMarcus.gint_normSq_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:42:39.291067+00:00
-- url     : https://prove2.me/submissions/b7590824-7ad5-4f0f-9849-bb6c3ba56035

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (x y : GInt) :
    (GInt.mul x y).normSq = x.normSq * y.normSq := by
  simp only [GInt.mul, GInt.normSq]
  -- Expand using canonical ordering: a1=x.re, a2=x.im, b1=y.re, b2=y.im
  let a1 := x.re; let a2 := x.im; let b1 := y.re; let b2 := y.im
  have sq_sub : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    intro u v; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
  have sq_add : ∀ u v : Int, (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
    intro u v; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
  have m_sq : ∀ u v : Int, (u * v) * (u * v) = (u * u) * (v * v) := by
    intro u v
    rw [Int.mul_assoc u v (u * v), ← Int.mul_assoc v u v, Int.mul_comm v u,
        Int.mul_assoc u v v, ← Int.mul_assoc u u (v * v)]
  have m_cross : (a1 * b1) * (a2 * b2) = (a1 * b2) * (a2 * b1) := by
    rw [Int.mul_assoc a1 b1 (a2 * b2), Int.mul_left_comm b1 a2 b2,
        ← Int.mul_assoc a1 a2 (b1 * b2), Int.mul_comm b1 b2,
        Int.mul_assoc a1 a2 (b2 * b1), Int.mul_left_comm a2 b2 b1,
        ← Int.mul_assoc a1 b2 (a2 * b1)]
  show (a1 * b1 - a2 * b2) * (a1 * b1 - a2 * b2) + (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) =
      (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2)
  rw [sq_sub, sq_add, m_sq, m_sq, m_sq, m_sq, m_cross, Int.add_mul, Int.mul_add, Int.mul_add]
  omega
