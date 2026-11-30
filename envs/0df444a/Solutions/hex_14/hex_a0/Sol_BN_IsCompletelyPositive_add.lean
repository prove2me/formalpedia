-- Prove2me | solution 1 for BN.IsCompletelyPositive.add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:31:36.283336+00:00
-- url     : https://prove2.me/submissions/fb81c8d4-13ea-42d8-9940-ade78abd2f12

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C D : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) (hD : IsCompletelyPositive D) :
    IsCompletelyPositive (C + D) := by
  obtain ⟨q, p, hp, rfl⟩ := hC
  obtain ⟨q', p', hp', rfl⟩ := hD
  refine ⟨q + q', Fin.addCases p p', ?_, ?_⟩
  · intro a i
    induction a using Fin.addCases with
    | left a => simp [hp a i]
    | right a => simp [hp' a i]
  · rw [Fin.sum_univ_add]
    simp
end IsCompletelyPositive
end BN
