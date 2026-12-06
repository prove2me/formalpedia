-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.finite_H_twist_free
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:03:44.089883+00:00
-- url     : https://prove2.me/submissions/3faa02ea-d3ab-4caf-acfa-f471ca5d2f66

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Theorems.hex_9d.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_H_twist_free_eq
import Theorems.hex_95.hex_36.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_H_twistingSheaf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem solution (I : Type u) [Finite I] (k : ℤ) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'}
      (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj (freeP A n I))) p) := by
  classical
  have := Fintype.ofFinite I
  have h1 : Module.Finite A (Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj
      (𝟙_ (projectiveSpace A n).Modules))) p) :=
    have := finite_H_twistingSheaf.{w'} (A := A) (n := n) k p
    Module.Finite.equiv (H_twistUnitEquiv (A := A) (n := n) k p).symm
  let Φ : (I → Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj
      (𝟙_ (projectiveSpace A n).Modules))) p) →ₗ[A]
      Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj (freeP A n I))) p :=
    ∑ i, (H.linearMap A ((twistEquiv k).functor.map (ιP i)) p).comp (LinearMap.proj i)
  refine Module.Finite.of_surjective Φ fun x => ⟨fun i =>
    H.linearMap A ((twistEquiv k).functor.map (πP i)) p x, ?_⟩
  conv_rhs => rw [H_twist_free_eq k p x]
  simp [Φ, LinearMap.sum_apply]
