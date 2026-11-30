-- Prove2me | Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:09:45.811999+00:00
-- url     : https://prove2.me/theorems/788a1a2f-889d-5390-ad92-a0c89334e1e7
-- title:
--   Stalk Specializes Bijective
-- statement:
--   Definitions and structural lemmas for Stalk Specializes Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
section Semi
variable {Ω Ω' E F : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F] [Module Ω' F]
end Semi
section Pull
variable {X X' : Scheme.{0}} {Ω Ω' E F : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F]
  [Module Ω' F] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
  {j : E →+ F}
end Pull
section Tens
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end Tens
section Chart
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
end Chart
section Block
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'} {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}
end Block
section Generic
variable {Ω₀ Ω₀' Ω Ω' : Type} [Field Ω₀] [Field Ω₀'] [Field Ω] [Field Ω']
end Generic
section Point
variable {X : Scheme.{0}} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂]
theorem spMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by
  simp [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
end Point
section Transport
variable {S : Scheme.{0}} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem alg_eq (a : R) : algebraMap R (DualNumber R) a = TrivSqZeroExt.inl a := rfl
theorem dualMap_comp (f : R →+* R') (g : R' →+* R'') : dualMap (g.comp f) = (dualMap g).comp (dualMap f) := by
  ext a <;> simp [dualMap]
theorem dualMap_algebraMap (f : R →+* R') :
    (dualMap f).comp (algebraMap R (DualNumber R)) = (algebraMap R' (DualNumber R')).comp f := by
  ext a <;> simp [dualMap, alg_eq]
theorem dualMap_fst (f : R →+* R') :
    (TrivSqZeroExt.fstHom R' R' R').toRingHom.comp (dualMap f) = f.comp (TrivSqZeroExt.fstHom R R R).toRingHom := by
  ext a <;> simp [dualMap, alg_eq]
theorem dualMap_epsMul (ψ : R ≃+* R') (c : R') :
    (dualMap ψ.toRingHom).comp (epsMul (ψ.symm c)) = (epsMul c).comp (dualMap ψ.toRingHom) := by
  ext a <;> simp [dualMap, epsMul, alg_eq]
def epsMap (ψ : R ≃+* R') {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx : spMap ψ.toRingHom ≫ x = x') : epsAt x' ⟶ epsAt x :=
  Over.homMk (spMap (dualMap ψ.toRingHom)) (by
    subst hx
    show spMap (dualMap ψ.toRingHom) ≫ spMap (algebraMap R (DualNumber R)) ≫ x =
      spMap (algebraMap R' (DualNumber R')) ≫ spMap ψ.toRingHom ≫ x
    rw [← Category.assoc, ← Category.assoc, ← spMap_comp, ← spMap_comp, dualMap_algebraMap])
theorem epsMap_left (ψ : R ≃+* R') {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx : spMap ψ.toRingHom ≫ x = x') : (epsMap ψ hx).left = spMap (dualMap ψ.toRingHom) := rfl
theorem symm_eq (ψ : R ≃+* R') {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx : spMap ψ.toRingHom ≫ x = x') : spMap ψ.symm.toRingHom ≫ x' = x := by
  subst hx
  have : ψ.symm.toRingHom.comp ψ.toRingHom = RingHom.id R := by ext; simp
  rw [← Category.assoc, ← spMap_comp, this]
  simp [spMap]
theorem epsMap_inv (ψ : R ≃+* R') {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx : spMap ψ.toRingHom ≫ x = x') (hx' : spMap ψ.symm.toRingHom ≫ x' = x) :
    epsMap ψ.symm hx' ≫ epsMap ψ hx = 𝟙 _ := by
  have h : ψ.symm.toRingHom.comp ψ.toRingHom = RingHom.id R := by ext; simp
  have h2 : dualMap (RingHom.id R) = RingHom.id _ := by ext a <;> simp [dualMap]
  apply Over.OverMorphism.ext
  show spMap (dualMap ψ.symm.toRingHom) ≫ spMap (dualMap ψ.toRingHom) = 𝟙 _
  rw [← spMap_comp, ← dualMap_comp, h, h2]
  simp [spMap]
theorem epsMap_inv' (ψ : R ≃+* R') {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx : spMap ψ.toRingHom ≫ x = x') (hx' : spMap ψ.symm.toRingHom ≫ x' = x) :
    epsMap ψ hx ≫ epsMap ψ.symm hx' = 𝟙 _ := by
  have h : ψ.toRingHom.comp ψ.symm.toRingHom = RingHom.id R' := by ext; simp
  have h2 : dualMap (RingHom.id R') = RingHom.id _ := by ext a <;> simp [dualMap]
  apply Over.OverMorphism.ext
  show spMap (dualMap ψ.toRingHom) ≫ spMap (dualMap ψ.symm.toRingHom) = 𝟙 _
  rw [← spMap_comp, ← dualMap_comp, h, h2]
  simp [spMap]
variable {G : Over S} [GrpObj G]
theorem tan_comp (ψ : R ≃+* R') {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx : spMap ψ.toRingHom ≫ x = x') {v : epsAt x ⟶ G} (hv : IsTanAt G x v) :
    IsTanAt G x' (epsMap ψ hx ≫ v) := by
  let B : Over.mk x' ⟶ Over.mk x := Over.homMk (spMap ψ.toRingHom) hx
  have h1 : (1 : Over.mk x' ⟶ G) = B ≫ 1 := (comp_one B).symm
  have h2 : (1 : Over.mk x' ⟶ G).left = spMap ψ.toRingHom ≫ (1 : Over.mk x ⟶ G).left :=
    congrArg (fun t => Over.Hom.left t) h1
  unfold IsTanAt at *
  rw [h2, ← hv]
  show spMap (TrivSqZeroExt.fstHom R' R' R').toRingHom ≫ spMap (dualMap ψ.toRingHom) ≫ v.left =
    spMap ψ.toRingHom ≫ spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ v.left
  rw [← Category.assoc, ← Category.assoc, ← spMap_comp, ← spMap_comp, dualMap_fst]
def transport (ψ : R ≃+* R') {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx : spMap ψ.toRingHom ≫ x = x') {E : Type} [AddCommGroup E] [Module R E] [Module R' E]
    (hs : ∀ (a : R) (e : E), ψ a • e = a • e) (M : LieModel G x E) : LieModel G x' E where
  pt e := epsMap ψ hx ≫ M.pt e
  tan e := tan_comp ψ hx (M.tan e)
  inj e e' h := M.inj (by
    have := congrArg (fun t => epsMap ψ.symm (symm_eq ψ hx) ≫ t) h
    simpa only [← Category.assoc, epsMap_inv, Category.id_comp] using this)
  onto v hv := by
    obtain ⟨e, he⟩ := M.onto _ (tan_comp ψ.symm (symm_eq ψ hx) hv)
    exact ⟨e, by rw [he, ← Category.assoc, epsMap_inv', Category.id_comp]⟩
  add e e' := by rw [M.add, comp_mul]
  smul c e := by
    have h1 : c • e = ψ.symm c • e := by rw [← hs, ψ.apply_symm_apply]
    rw [h1, Over.comp_left, Over.comp_left, M.smul, epsMap_left, ← Category.assoc, ← Category.assoc]
    congr 1
    show spMap (dualMap ψ.toRingHom) ≫ spMap (epsMul (ψ.symm c)) = spMap (epsMul c) ≫ spMap (dualMap ψ.toRingHom)
    rw [← spMap_comp, ← spMap_comp, dualMap_epsMul]
end Transport
section Eig
variable {Ω Ω' E F O : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F] [Module Ω' F]
  [CommRing O]
end Eig
end GlobalTheory.CompanionTheory.Ar.FlagPull


