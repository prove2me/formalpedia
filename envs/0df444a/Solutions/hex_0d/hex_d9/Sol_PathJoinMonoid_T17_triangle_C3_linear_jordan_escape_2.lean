-- Prove2me | solution 2 for PathJoinMonoid.T17_triangle_C3_linear_jordan_escape
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:32:33.808847+00:00
-- url     : https://prove2.me/submissions/ef2fec87-c46b-4299-b0c0-017a8642eabf

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨2, 1, -1, 0⟩ k = ⟨(k : Int) + 1, (k : Int), -(k : Int), 1 - (k : Int)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mul (mpow ⟨2, 1, -1, 0⟩ k) ⟨2, 1, -1, 0⟩ = _
    rw [ih]
    simp only [mul, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
