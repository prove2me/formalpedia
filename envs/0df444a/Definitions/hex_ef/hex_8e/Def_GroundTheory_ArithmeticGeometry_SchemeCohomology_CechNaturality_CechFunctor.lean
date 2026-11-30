-- Prove2me | Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:51:23.444151+00:00
-- url     : https://prove2.me/theorems/ef8edbc4-b4be-4250-bd6d-260b1a62ccf9
-- title:
--   Cech Functor
-- statement:
--   Definitions and structural lemmas for Cech Functor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def
import Theorems.hex_d2.hex_18.Thm_GroundTheory_Arith_SchemeCoh_push_comp
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Arith_SchemeCoh_push_d
import Theorems.hex_61.hex_ba.Thm_GroundTheory_Arith_SchemeCoh_push_id
import Theorems.hex_2a.hex_83.Thm_P2M_GroundTheory_Arith_SchemeCoh_push_zero__4bd36dbeb085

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
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
section Map
variable {P P' P'' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
lemma push_add (φ ψ : P ⟶ P') (n : ℕ) (σ : Cochain P U n) :
    push U (φ + ψ) n σ = push U φ n σ + push U ψ n σ := by
  funext i
  simp [push]
lemma push_mem_cocycles (φ : P ⟶ P') {n : ℕ} {σ : Cochain P U n} (hσ : σ ∈ cocycles P U n) :
    push U φ n σ ∈ cocycles P' U n := by
  rw [mem_cocycles] at hσ ⊢
  rw [← push_d, hσ, map_zero]
lemma push_mem_coboundaries (φ : P ⟶ P') {n : ℕ} {σ : Cochain P U n}
    (hσ : σ ∈ coboundaries P U n) : push U φ n σ ∈ coboundaries P' U n := by
  cases n with
  | zero =>
    rw [coboundaries_zero, AddSubgroup.mem_bot] at hσ ⊢
    rw [hσ, map_zero]
  | succ n =>
    rw [coboundaries_succ] at hσ ⊢
    obtain ⟨τ, rfl⟩ := hσ
    exact ⟨push U φ n τ, (push_d U φ n τ).symm⟩
def cocyclesMap (φ : P ⟶ P') (n : ℕ) : cocycles P U n →+ cocycles P' U n :=
  AddMonoidHom.codRestrict ((push U φ n).comp (cocycles P U n).subtype) (cocycles P' U n)
    fun σ => push_mem_cocycles U φ σ.2
def cechHMap (φ : P ⟶ P') (n : ℕ) : cechH P U n →+ cechH P' U n :=
  QuotientAddGroup.map _ _ (cocyclesMap U φ n) fun σ hσ => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    exact push_mem_coboundaries U φ (AddSubgroup.mem_addSubgroupOf.1 hσ)
lemma cls_congr {P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} {n : ℕ} {σ σ' : Cochain P U n} (h : σ = σ')
    (hσ : d P U n σ = 0) (hσ' : d P U n σ' = 0) : cls σ hσ = cls σ' hσ' := by
  subst h
  rfl
lemma cechHMap_cls (φ : P ⟶ P') {n : ℕ} (σ : Cochain P U n) (hσ : d P U n σ = 0) :
    cechHMap U φ n (cls σ hσ) = cls (push U φ n σ) (by rw [← push_d, hσ, map_zero]) := rfl
lemma cechHMap_id (n : ℕ) (x : cechH P U n) : cechHMap U (𝟙 P) n x = x := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  rw [cechHMap_cls]
  exact cls_congr U (push_id U n σ) _ _
lemma cechHMap_comp (φ : P ⟶ P') (ψ : P' ⟶ P'') (n : ℕ) (x : cechH P U n) :
    cechHMap U (φ ≫ ψ) n x = cechHMap U ψ n (cechHMap U φ n x) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  rw [cechHMap_cls, cechHMap_cls, cechHMap_cls]
  exact cls_congr U (push_comp U φ ψ n σ).symm _ _
lemma cechHMap_add (φ ψ : P ⟶ P') (n : ℕ) (x : cechH P U n) :
    cechHMap U (φ + ψ) n x = cechHMap U φ n x + cechHMap U ψ n x := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  rw [cechHMap_cls, cechHMap_cls, cechHMap_cls]
  refine (cls_congr U (push_add U φ ψ n σ) _ ?_).trans (cls_add _ _ _ _ _)
  rw [map_add, ← push_d, ← push_d, hσ, map_zero, map_zero, add_zero]
lemma cechHMap_zero (n : ℕ) (x : cechH P U n) : cechHMap U (0 : P ⟶ P') n x = 0 := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  rw [cechHMap_cls]
  exact (cls_congr U (push_zero' U n σ) _ (map_zero _)).trans cls_zero
variable (P) in

def cechH.endRingHom (n : ℕ) : End P →+* AddMonoid.End (cechH P U n) where
  toFun φ := cechHMap U φ n
  map_one' := by
    ext x
    exact cechHMap_id U n x
  map_mul' φ ψ := by
    ext x
    exact cechHMap_comp U ψ φ n x
  map_zero' := by
    ext x
    exact cechHMap_zero U n x
  map_add' φ ψ := by
    ext x
    exact cechHMap_add U φ ψ n x
end Map
section Delta
variable {F I Q F' I' Q' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} {f : F ⟶ I} {g : I ⟶ Q}
  {f' : F' ⟶ I'} {g' : I' ⟶ Q'} {U}
  (hS : IsCechShortExact U f g) (hS' : IsCechShortExact U f' g')
  (α₁ : F ⟶ F') (α₂ : I ⟶ I') (α₃ : Q ⟶ Q') (h₁₂ : f ≫ α₂ = α₁ ≫ f') (h₂₃ : g ≫ α₃ = α₂ ≫ g')
include h₁₂ h₂₃
end Delta
section HDelta
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S')
end HDelta
section Zero
variable {P P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
end Zero
section Module
variable {X : Scheme.{u}} {ι : Type w} (U : ι → X.Opens) (A : Type*) [CommRing A]
  [Algebra A Γ(X, ⊤)]
def sheafEndRingHom (G : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}) :
    End G →+* End G.obj where
  toFun φ := φ.hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def cechH.actRingHom (F : X.Modules) (n : ℕ) :
    A →+* AddMonoid.End (cechH (modulesAb F).obj U n) :=
  (((cechH.endRingHom U (modulesAb F).obj n).comp (sheafEndRingHom (modulesAb F))).comp
    (smulAbRingHom F)).comp (algebraMap A Γ(X, ⊤))
instance cechH.instModule (F : X.Modules) (n : ℕ) : Module A (cechH (modulesAb F).obj U n) :=
  Module.compHom _ (cechH.actRingHom U A F n)
lemma cechH.smul_def (F : X.Modules) (n : ℕ) (a : A) (x : cechH (modulesAb F).obj U n) :
    a • x = cechHMap U (smulAbRingHom F (algebraMap A Γ(X, ⊤) a)).hom n x := rfl
def cechH.linearMap {F G : X.Modules} (φ : F ⟶ G) (n : ℕ) :
    cechH (modulesAb F).obj U n →ₗ[A] cechH (modulesAb G).obj U n where
  toFun := cechHMap U (modulesAbMap φ).hom n
  map_add' := map_add _
  map_smul' a x := by
    simp only [cechH.smul_def, RingHom.id_apply]
    have h := congrArg (fun f => f.hom) (smulAbRingHom_comp φ (algebraMap A Γ(X, ⊤) a))
    rw [← cechHMap_comp, ← cechHMap_comp]
    exact congrArg (fun f => cechHMap U f n x) h
end Module
end
end GroundTheory.Arith.SchemeCoh


