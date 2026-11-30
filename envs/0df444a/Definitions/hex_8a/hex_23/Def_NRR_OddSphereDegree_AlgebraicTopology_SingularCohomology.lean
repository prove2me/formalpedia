-- Prove2me | Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:52:24.309719+00:00
-- url     : https://prove2.me/theorems/8a23c8b4-944c-4b9f-a064-f05a3f6264aa
-- title:
--   Singular Cohomology
-- statement:
--   Definitions and structural lemmas for Singular Cohomology, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
noncomputable def singularCochainComplexFunctor (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) :
    TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).op
    ⋙ HomologicalComplex.opFunctor _ _
    ⋙ ((linearYoneda R (ModuleCat.{0} R)).obj M).mapHomologicalComplex _
noncomputable def singularCohomologyFunctor (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R :=
  singularCochainComplexFunctor R M ⋙ HomologicalComplex.homologyFunctor _ _ n
noncomputable abbrev singularCohomologyZMod2 (n : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2) :=
  singularCohomologyFunctor (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n
noncomputable abbrev singularCochainComplexZMod2 :
    TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  singularCochainComplexFunctor (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
end SphereOddDegree


