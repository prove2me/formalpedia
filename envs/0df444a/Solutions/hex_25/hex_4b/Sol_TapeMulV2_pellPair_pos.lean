-- Prove2me | solution 1 for TapeMulV2.pellPair_pos
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:40.383437+00:00
-- url     : https://prove2.me/submissions/d91c0164-a76f-4bd9-83a2-4c5e595b9612

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Mathlib.Tactic

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem aux_succ (j : Nat) : pellPair (j+1) = ((pellPair j).1 + 2 * (pellPair j).2, (pellPair j).1 + (pellPair j).2) := by
  show (match pellPair j with | (p, q) => (p + 2 * q, p + q)) = _
  rcases pellPair j with ⟨p, q⟩; rfl
theorem aux_pos (j : Nat) : (pellPair j).2 ≤ (pellPair j).1 ∧ 1 ≤ (pellPair j).2 := by
  induction j with
  | zero => decide
  | succ j ih => rw [aux_succ]; simp only; omega

theorem solution (j : Nat) : (pellPair j).2 ≤ (pellPair j).1 ∧ 1 ≤ (pellPair j).2 := by 
  exact aux_pos j
