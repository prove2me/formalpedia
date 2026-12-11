-- Prove2me | solution 1 for PathJoinMonoid.T17_triangle_C3_linear_jordan_escape
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:31:55.732344+00:00
-- url     : https://prove2.me/submissions/c9a809d3-c967-4c6f-90ae-ca3af18af940

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨2, 1, -1, 0⟩ k = ⟨(k : Int) + 1, (k : Int), -(k : Int), 1 - (k : Int)⟩ := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [mpow, ih, mul]
    push_cast
    congr 1 <;> ring
