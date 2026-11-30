-- Prove2me | Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:20:45.951492+00:00
-- url     : https://prove2.me/theorems/9b137df7-3963-5eb3-931c-fcbe9f0b766f
-- title:
--   Serre PAux
-- statement:
--   Definitions and structural lemmas for Serre PAux, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerrePAux.lean

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_54.hex_3c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isInvertibleSheaf_twistingSheaf
import Theorems.hex_ba.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_tensorEquivOfInvertible_functor
import Theorems.hex_a7.hex_45.Thm_P2M_GroundTheory_Arith_SchemeCoh_H___naturality_5bd251632428

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
section Additive
variable {X : Scheme.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
def H.linearEquivOfIso {F G : X.Modules} (e : F ≅ G) (p : ℕ) :
    Sheaf.H.{w'} (modulesAb F) p ≃ₗ[A] Sheaf.H.{w'} (modulesAb G) p :=
  ((H.moduleFunctor.{w'} A p).mapIso e).toLinearEquiv
end Additive
section Delta
variable {X : Scheme.{u}}
def abSC (S : ShortComplex X.Modules) :
    ShortComplex (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}) :=
  ShortComplex.mk (modulesAbMap S.f) (modulesAbMap S.g) (by
    rw [← modulesAbMap_comp, S.zero]
    exact (SheafOfModules.toSheaf X.ringCatSheaf).map_zero _ _)
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
  {S : ShortComplex X.Modules} (hS : (abSC S).ShortExact)
def abSmulEnd (S : ShortComplex X.Modules) (r : Γ(X, ⊤)) : abSC S ⟶ abSC S where
  τ₁ := modulesAbMap (smulHom S.X₁ r)
  τ₂ := modulesAbMap (smulHom S.X₂ r)
  τ₃ := modulesAbMap (smulHom S.X₃ r)
  comm₁₂ := smulAbRingHom_comp S.f r
  comm₂₃ := smulAbRingHom_comp S.g r
def H.δLinear (p : ℕ) :
    Sheaf.H.{w'} (modulesAb S.X₃) p →ₗ[A] Sheaf.H.{w'} (modulesAb S.X₁) (p + 1) where
  toFun := H.δ hS p (p + 1) rfl
  map_add' := map_add _
  map_smul' a x :=
    H.δ_naturality hS hS (abSmulEnd S (algebraMap A Γ(X, ⊤) a)) p (p + 1) rfl x
end Delta
section Finite
end Finite
section Sandwich
variable {X : Scheme.{u}}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
  {S : ShortComplex X.Modules} (hS : S.ShortExact)
end Sandwich
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
abbrev twistEquiv (k : ℤ) : (projectiveSpace A n).Modules ≌ (projectiveSpace A n).Modules :=
  tensorEquivOfInvertible (isInvertibleSheaf_twistingSheaf (A := A) (n := n) k)
lemma twistEquiv_obj (k : ℤ) (M : (projectiveSpace A n).Modules) :
    (twistEquiv k).functor.obj M = twist M k := by
  rw [twistEquiv, tensorEquivOfInvertible_functor]
  rfl
variable (A n) in

abbrev freeP (I : Type u) : (projectiveSpace A n).Modules :=
  SheafOfModules.free (R := (projectiveSpace A n).ringCatSheaf) I
def ιP {I : Type u} (i : I) : 𝟙_ (projectiveSpace A n).Modules ⟶ freeP A n I :=
  SheafOfModules.ιFree i
def πP {I : Type u} [DecidableEq I] (i : I) : freeP A n I ⟶ 𝟙_ (projectiveSpace A n).Modules :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I) fun j => if j = i then 𝟙 _ else 0
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
def H_twistUnitEquiv (k : ℤ) (p : ℕ) :
    Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj
      (𝟙_ (projectiveSpace A n).Modules))) p ≃ₗ[A]
      Sheaf.H.{w'} (modulesAb (twistingSheaf (grading A n) k)) p :=
  H.linearEquivOfIso A (eqToIso (twistEquiv_obj k _) ≪≫ λ_ _) p
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh


