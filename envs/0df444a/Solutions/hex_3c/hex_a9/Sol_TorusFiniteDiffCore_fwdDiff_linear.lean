-- Prove2me | solution 1 for TorusFiniteDiffCore.fwdDiff_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:35:05.639543+00:00
-- url     : https://prove2.me/submissions/e559fa12-9932-44aa-adaf-25fddd072de2

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem solution (k : Nat) (f g : Int → Int) (c x : Int) :
    fwdDiff k (fun t => f t + g t) x = fwdDiff k f x + fwdDiff k g x ∧
    fwdDiff k (fun t => c * f t) x = c * fwdDiff k f x := by
  induction k generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 := ih (x + 1)
    have h0 := ih x
    constructor
    · unfold fwdDiff
      rw [h1.1, h0.1]
      omega
    · unfold fwdDiff
      rw [h1.2, h0.2]
      exact (Int.mul_sub c (fwdDiff k f (x + 1)) (fwdDiff k f x)).symm
