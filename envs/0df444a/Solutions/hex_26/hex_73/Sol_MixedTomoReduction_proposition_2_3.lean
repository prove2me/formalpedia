-- Prove2me | solution 1 for MixedTomoReduction.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:41:01.890073+00:00
-- url     : https://prove2.me/submissions/0b21b9c4-90e6-4fb4-a32b-9b2b89a978aa

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

noncomputable section
namespace MixedTomoReduction
open Matrix MeasureTheory MixedCloning.Optimal


end MixedTomoReduction

open MixedTomoReduction Matrix MeasureTheory MixedCloning.Optimal

theorem solution (d r n : ℕ) (π : Equiv.Perm (Fin n)) :
    permMatrix (a := Fin d × Fin r) n π =
      pairOp (permMatrix (a := Fin d) n π) (permMatrix (a := Fin r) n π) := by
  ext i j
  have key : (i = j ∘ π.symm) ↔ ((fun t => (i t).1) = (fun t => (j t).1) ∘ π.symm ∧
      (fun t => (i t).2) = (fun t => (j t).2) ∘ π.symm) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; funext t; exact Prod.ext (congrFun h1 t) (congrFun h2 t)
  simp only [permMatrix, pairOp]
  by_cases h1 : (fun t => (i t).1) = (fun t => (j t).1) ∘ π.symm <;>
  by_cases h2 : (fun t => (i t).2) = (fun t => (j t).2) ∘ π.symm <;>
  simp [key, h1, h2]
