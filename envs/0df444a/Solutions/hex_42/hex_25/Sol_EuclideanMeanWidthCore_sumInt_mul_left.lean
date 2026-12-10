-- Prove2me | solution 1 for EuclideanMeanWidthCore.sumInt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:54:58.836836+00:00
-- url     : https://prove2.me/submissions/9c257109-0fa6-43e2-a972-fab2daa5a1bf

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (c : Int) (f : Fin n → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind
