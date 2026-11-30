-- Prove2me | solution 1 for Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:06.267914+00:00
-- url     : https://prove2.me/submissions/40395057-6e97-4997-a110-a5859eec655f

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
variable (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
open Section4.RealForms.RealCuspForm
variable {k : ℤ}
open Section4.RealForms.RealCuspForm.Coordinates
noncomputable section
namespace Section4.RealForms.RealCuspForm.Coordinates
theorem _root_.solution (n : ℕ) (v : Space k) :
    coeffContinuous n v = RealCuspForm.coeff (toForm k v) n :=
  rfl
end Section4.RealForms.RealCuspForm.Coordinates
