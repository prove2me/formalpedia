-- Prove2me | Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
-- name    : Section4_RealCuspSignChange
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:45:48.246526+00:00
-- url     : https://prove2.me/theorems/20c3e4ce-de37-4b4e-a671-d66fa90f4ed2
-- title:
--   Real Cusp Sign Change
-- statement:
--   Definitions and structural lemmas for Real Cusp Sign Change, from Paul Jenkins (jenkins-byu/nonnegativity-cutoffs-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nonnegativity cutoffs for level-one real modular forms development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealCuspSignChange.lean

import Definitions.hex_f8.hex_1a.Def_Section4_LSeriesPositivity
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.LFunction
set_option autoImplicit false
open Filter Set
open scoped ComplexOrder MatrixGroups UpperHalfPlane
namespace Section4.RealForms.RealCuspForm
variable {k : ℤ}
noncomputable def complexCoeffs (f : RealCuspForm k) : ℕ → ℂ :=
  fun n ↦ (UpperHalfPlane.qExpansion 1 (f : CuspForm 𝒮ℒ k)).coeff n
namespace Coordinates
end Coordinates
end Section4.RealForms.RealCuspForm


