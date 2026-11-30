-- Prove2me | Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
-- name    : Section4_EisensteinDomination
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:50:01.768775+00:00
-- url     : https://prove2.me/theorems/863e3043-ea08-52ee-9c7e-a3e668e47fbe
-- title:
--   Eisenstein Domination
-- statement:
--   Definitions and structural lemmas for Eisenstein Domination, from Paul Jenkins (jenkins-byu/nonnegativity-cutoffs-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nonnegativity cutoffs for level-one real modular forms development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
namespace Section4.RealForms
open UpperHalfPlane
namespace EisensteinDomination
noncomputable def cuspGrowth (k n : ℕ) : ℝ :=
  (n : ℝ) ^ (((k : ℤ) : ℝ) / 2)
noncomputable def basisVector (k : ℕ)
    (i : Fin (RealCuspForm.Coordinates.dimension (k : ℤ))) :
    RealCuspForm.Coordinates.Space (k : ℤ) :=
  Pi.single i 1
noncomputable def basisCoeff (k : ℕ)
    (i : Fin (RealCuspForm.Coordinates.dimension (k : ℤ))) (n : ℕ) : ℝ :=
  RealCuspForm.Coordinates.coeffContinuous n (basisVector k i)
noncomputable def basisAbsSum (k n : ℕ) : ℝ :=
  ∑ i : Fin (RealCuspForm.Coordinates.dimension (k : ℤ)), |basisCoeff k i n|
end EisensteinDomination
end Section4.RealForms


