-- Prove2me | Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
-- name    : FiniteFields_Etale_IndEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:11.537645+00:00
-- url     : https://prove2.me/theorems/3d3932f3-c4b7-5bed-979a-0c2bdd6dd469
-- title:
--   Ind-étale ring maps
-- statement:
--   Let $f\colon A\to B$ be a homomorphism of commutative rings in a universe $u$.
--
--   An **ind-étale presentation** of $f$ consists of a small filtered category, a diagram of étale $A$-algebras indexed by it, a colimit cocone of that diagram in $A$-algebras, and an isomorphism of $A$-algebras between its apex and $B$ (with the algebra structure given by $f$). The map $f$ is **ind-étale** if it admits such a presentation.
--
--   - The identity is ind-étale; every étale map is ind-étale.
--   - A composite of ind-étale maps is ind-étale; the composition of presentations is constructed.
--
--   The proofs pass through Mathlib's ind-closure of a morphism property, applied to étale maps of commutative rings.
-- source:
--   Ind-closure of a morphism property: Mathlib, `CategoryTheory.MorphismProperty.ind`. No published text was used for this bundle. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ind-étale ring maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- A presentation of a ring map as a filtered colimit of étale algebras over its source: a filtered diagram of étale algebras, a colimit cocone, and an isomorphism of its apex with the target. -/
structure IndEtalePresentation (f : A →+* B) where

  Index : Type u
  [categoryIndex : SmallCategory Index]
  [filteredIndex : IsFiltered Index]

  diagram : Index ⥤ CommAlgCat.{u} A

  etale : ∀ j, Algebra.Etale A (diagram.obj j)

  cocone : Cocone diagram

  isColimit : IsColimit cocone

  targetIso : letI := f.toAlgebra; cocone.pt ≅ CommAlgCat.of A B

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation

private def etaleMorphismProperty : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.Etale

private theorem toMorphismInd {f : A →+* B} (P : IndEtalePresentation f) :
    etaleMorphismProperty.ind.{u} (CommRingCat.ofHom f) := by
  letI : Algebra A B := f.toAlgebra
  rw [MorphismProperty.ind_iff_ind_underMk]
  let pres : ColimitPresentation P.Index (CommAlgCat.of A B) :=
    { diag := P.diagram
      ι := P.cocone.ι ≫ (Functor.const P.Index).map P.targetIso.hom
      isColimit := P.isColimit.ofIsoColimit (Cocone.ext P.targetIso) }
  refine ⟨P.Index, inferInstance, inferInstance,
    pres.map (commAlgCatEquivUnder (CommRingCat.of A)).functor, ?_⟩
  intro j
  exact (RingHom.etale_algebraMap (R := A) (S := P.diagram.obj j)).mpr (P.etale j)

private noncomputable def ofMorphismInd {f : A →+* B}
    (h : etaleMorphismProperty.ind.{u} (CommRingCat.ofHom f)) : IndEtalePresentation f := by
  let h' := (MorphismProperty.ind_iff_ind_underMk (P := etaleMorphismProperty)
    (CommRingCat.ofHom f)).mp h
  let J := Classical.choose h'
  letI : SmallCategory J := Classical.choose (Classical.choose_spec h')
  letI : IsFiltered J := Classical.choose (Classical.choose_spec (Classical.choose_spec h'))
  let pres := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec h')))
  let hpres := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec h')))
  let pres' := pres.map (commAlgCatEquivUnder (CommRingCat.of A)).inverse
  exact
    { Index := J
      diagram := pres'.diag
      etale := fun j ↦ hpres j
      cocone := pres'.cocone
      isColimit := pres'.isColimit
      targetIso := Iso.refl _ }

private instance etaleMorphismProperty_isStableUnderCobaseChange : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private theorem etalePreIndSpreads :
    MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} := by
  constructor
  intro J _ _ D c hc T f hf
  letI : Algebra c.pt T := f.hom.toAlgebra
  letI : Algebra.Etale c.pt T := hf
  let R₀ : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
  letI : Algebra R₀ c.pt := (CommRingCat.isInitial.to c.pt).hom.toAlgebra
  letI : IsNoetherianRing R₀ := by
    dsimp [R₀]
    exact isNoetherianRing_of_ringEquiv ℤ
      (ULift.ringEquiv.{0, u} (R := ℤ)).symm
  obtain ⟨A₀, T₀, _, _, hA₀, hT₀, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg R₀ c.pt T
  let zA₀ : R₀ ⟶ CommRingCat.of A₀ := CommRingCat.isInitial.to _
  let α : (Functor.const J).obj R₀ ⟶ D :=
    { app := fun j ↦ CommRingCat.isInitial.to _
      naturality := by
        intro i j q
        exact CommRingCat.isInitial.hom_ext _ _ }
  have hfpAlg : Algebra.FinitePresentation R₀ A₀ :=
    Algebra.FinitePresentation.of_finiteType.mp
      ((Subalgebra.fg_iff_finiteType A₀).mp hA₀)
  have hfp : zA₀.hom.FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr hfpAlg
  obtain ⟨j, k, hk₀, hk⟩ :=
    RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      (R := R₀) (F := D) (α := α) (f := zA₀) (c := c) hc hfp
      (CommRingCat.ofHom A₀.val.toRingHom) (by
        intro i
        exact CommRingCat.isInitial.hom_ext _ _)
  letI : Algebra A₀ (D.obj j) := k.hom.toAlgebra
  let djToTarget : D.obj j →ₐ[A₀] c.pt :=
    { (c.ι.app j).hom with
      commutes' := fun x ↦ by
        exact congrArg (fun q : CommRingCat.of A₀ ⟶ c.pt ↦ q x) hk.symm }
  let T' := (D.obj j) ⊗[A₀] T₀
  let gAlg : T' →ₐ[A₀] T :=
    (e.symm.restrictScalars A₀).toAlgHom.comp
      (Algebra.TensorProduct.map djToTarget (AlgHom.id A₀ T₀))
  letI : Algebra (D.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  letI : Algebra (D.obj j) T := (f.hom.comp (c.ι.app j).hom).toAlgebra
  let t₀ToT : T₀ →ₐ[A₀] T :=
    { toRingHom := e.symm.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
      commutes' := fun x ↦ by
        change e.symm (1 ⊗ₜ[A₀] algebraMap A₀ T₀ x) = f.hom (A₀.val x)
        rw [← Algebra.TensorProduct.algebraMap_apply']
        exact e.symm.commutes (A₀.val x) }
  letI : Algebra T₀ T := t₀ToT.toRingHom.toAlgebra
  letI : Algebra T₀ T' := Algebra.TensorProduct.rightAlgebra
  letI : Algebra T' T := gAlg.toRingHom.toAlgebra
  haveI : IsScalarTower A₀ (D.obj j) c.pt :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      exact congrArg (fun q : CommRingCat.of A₀ ⟶ c.pt ↦ q x) hk
  haveI : IsScalarTower (D.obj j) c.pt T :=
    IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  haveI : IsScalarTower A₀ T₀ T :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      exact (t₀ToT.commutes x).symm
  have hBig : Algebra.IsPushout A₀ c.pt T₀ T := by
    constructor
    exact IsBaseChange.of_equiv e.symm.toLinearEquiv (fun _ ↦ rfl)
  haveI : IsScalarTower A₀ (D.obj j) T' := inferInstance
  haveI : IsScalarTower A₀ T₀ T' := inferInstance
  haveI : IsScalarTower (D.obj j) T' T :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change f.hom ((c.ι.app j).hom x) =
        e.symm (Algebra.TensorProduct.map djToTarget (AlgHom.id A₀ T₀) (x ⊗ₜ[A₀] 1))
      rw [Algebra.TensorProduct.map_tmul]
      exact (e.symm.commutes ((c.ι.app j).hom x)).symm
  haveI : IsScalarTower T₀ T' T :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change e.symm (1 ⊗ₜ[A₀] x) =
        e.symm (Algebra.TensorProduct.map djToTarget (AlgHom.id A₀ T₀) (1 ⊗ₜ[A₀] x))
      rw [Algebra.TensorProduct.map_tmul]
      simp
  haveI : IsScalarTower A₀ T' T :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (gAlg.commutes x).symm
  haveI : Algebra.IsPushout A₀ (D.obj j) T₀ T' := inferInstance
  have hRight : Algebra.IsPushout (D.obj j) c.pt T' T :=
    (Algebra.IsPushout.comp_iff (T := c.pt) A₀ (D.obj j) T₀
      (S' := T') (T' := T)).mp hBig
  letI : Algebra.IsPushout (D.obj j) c.pt T' T := hRight
  refine ⟨j, CommRingCat.of T',
    CommRingCat.ofHom (algebraMap (D.obj j) T'), CommRingCat.ofHom gAlg.toRingHom, ?_, ?_⟩
  · change IsPushout (CommRingCat.ofHom (algebraMap (D.obj j) c.pt))
      (CommRingCat.ofHom (algebraMap (D.obj j) T')) f (CommRingCat.ofHom gAlg.toRingHom)
    exact CommRingCat.isPushout_of_isPushout (D.obj j) c.pt T' T
  · change RingHom.Etale (algebraMap (D.obj j) T')
    exact (RingHom.etale_algebraMap (R := D.obj j) (S := T')).mpr
      (Algebra.Etale.baseChange A₀ T₀ (D.obj j))

private instance etaleMorphismProperty_preIndSpreads : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance etaleMorphismProperty_isStableUnderComposition : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

set_option backward.isDefEq.respectTransparency false in
private theorem etaleInd_comp {X Y Z : CommRingCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : etaleMorphismProperty.ind.{u} f) (hg : etaleMorphismProperty.ind.{u} g) :
    etaleMorphismProperty.ind.{u} (f ≫ g) := by
  rw [MorphismProperty.ind_iff_ind_underMk] at hf hg ⊢
  obtain ⟨J₁, _, _, P₁, hP₁⟩ := hf
  obtain ⟨J₂, _, _, P₂, hP₂⟩ := hg
  let D₁ : J₁ ⥤ CommRingCat.{u} := P₁.diag ⋙ Under.forget X
  let c₁ : Cocone D₁ := (Under.forget X).mapCocone P₁.cocone
  let hc₁ : IsColimit c₁ := isColimitOfPreserves (Under.forget X) P₁.isColimit
  have spread (j : J₂) : ∃ (i : J₁) (T : CommRingCat.{u})
      (q : D₁.obj i ⟶ T) (r : T ⟶ (P₂.diag.obj j).right),
      IsPushout (c₁.ι.app i) q (P₂.diag.obj j).hom r ∧ etaleMorphismProperty q :=
    etaleMorphismProperty.exists_isPushout_of_isFiltered hc₁
      (P₂.diag.obj j).hom (hP₂ j)
  choose i T q r hsq hq using spread
  let t₁ : (Functor.const J₁).obj X ⟶ D₁ :=
    { app := fun j ↦ (P₁.diag.obj j).hom
      naturality := fun _ _ a ↦ by
        change (P₁.diag.obj _).hom =
          (P₁.diag.obj _).hom ≫ (P₁.diag.map a).right
        exact (P₁.diag.map a).w.symm }
  let D' (j : J₂) : Under (i j) ⥤ CommRingCat.{u} :=
    (Under.post D₁ ⋙ Under.pushout (q j)) ⋙ Under.forget _
  let c' (j : J₂) : Cocone (D' j) :=
    ((Under.pushout (q j) ⋙ Under.forget _).mapCocone (c₁.underPost (i j))).extend
      (hsq j).isoPushout.inv
  let hc' (j : J₂) : IsColimit (c' j) :=
    IsColimit.extendIso _ (isColimitOfPreserves _ (hc₁.underPost (i j)))
  let s' (j : J₂) : (Functor.const (Under (i j))).obj X ⟶ D' j :=
    { app := fun k ↦ t₁.app k.right ≫ pushout.inl _ _
      naturality := fun k l a ↦ by
        let u : D₁.obj k.right ⟶ D₁.obj l.right := ((Under.post D₁).map a).right
        let p : (D' j).obj k ⟶ (D' j).obj l := (D' j).map a
        have h : t₁.app l.right =
            t₁.app k.right ≫ u := by
          exact (P₁.diag.map a.right).w.symm
        have hp : pushout.inl ((Under.post D₁).obj k).hom (q j) ≫ p =
            u ≫ pushout.inl ((Under.post D₁).obj l).hom (q j) := by
          dsimp [p, D', Under.pushout]
          exact pushout.inl_desc _ _ _
        change t₁.app l.right ≫ pushout.inl ((Under.post D₁).obj l).hom (q j) =
          (t₁.app k.right ≫ pushout.inl ((Under.post D₁).obj k).hom (q j)) ≫ p
        calc
          _ = (t₁.app k.right ≫ u) ≫
              pushout.inl ((Under.post D₁).obj l).hom (q j) :=
                congrArg (fun z ↦ z ≫ pushout.inl ((Under.post D₁).obj l).hom (q j)) h
          _ = t₁.app k.right ≫
              (u ≫ pushout.inl ((Under.post D₁).obj l).hom (q j)) := Category.assoc _ _ _
          _ = t₁.app k.right ≫
              (pushout.inl ((Under.post D₁).obj k).hom (q j) ≫ p) :=
                congrArg (fun z ↦ t₁.app k.right ≫ z) hp.symm
          _ = _ := (Category.assoc _ _ _).symm }
  let D₂ : J₂ ⥤ CommRingCat.{u} := P₂.diag ⋙ Under.forget Y
  let c₂ : Cocone D₂ := (Under.forget Y).mapCocone P₂.cocone
  let hc₂ : IsColimit c₂ := isColimitOfPreserves (Under.forget Y) P₂.isColimit
  let t₂ : (Functor.const J₂).obj Y ⟶ D₂ :=
    { app := fun j ↦ (P₂.diag.obj j).hom
      naturality := fun _ _ a ↦ by
        change (P₂.diag.obj _).hom =
          (P₂.diag.obj _).hom ≫ (P₂.diag.map a).right
        exact (P₂.diag.map a).w.symm }
  let a₂ : (Functor.const J₂).obj X ⟶ D₂ := (Functor.const J₂).map f ≫ t₂
  have ha₂ (j : J₂) : a₂.app j ≫ c₂.ι.app j = f ≫ g := by
    change (f ≫ (P₂.diag.obj j).hom) ≫ (P₂.ι.app j).right = f ≫ g
    rw [Category.assoc, (P₂.ι.app j).w]
    rfl
  letI : Nonempty J₂ := IsFiltered.nonempty
  let outer : ColimitPresentation J₂ (Under.mk (f ≫ g)) :=
    { diag := Under.lift D₂ a₂
      ι := (Under.liftCocone D₂ a₂ c₂ (f ≫ g) ha₂).ι
      isColimit := Under.isColimitLiftCocone D₂ a₂ c₂ (f ≫ g) ha₂ hc₂ }
  have hs' (j : J₂) (k : Under (i j)) :
      (s' j).app k ≫ (c' j).ι.app k = a₂.app j := by
    let d := pushout.desc
      (c₁.ι.app k.right ≫ pushout.inl (c₁.ι.app (i j)) (q j))
      (pushout.inr (c₁.ι.app (i j)) (q j))
      (by
        have hk : ((Under.post D₁).obj k).hom ≫ c₁.ι.app k.right =
            c₁.ι.app (i j) := c₁.w k.hom
        calc
          (((Under.post D₁).obj k).hom ≫ c₁.ι.app k.right) ≫
              pushout.inl (c₁.ι.app (i j)) (q j) =
              c₁.ι.app (i j) ≫
                pushout.inl (c₁.ι.app (i j)) (q j) := by
                  rw [hk]
          _ = q j ≫ pushout.inr (c₁.ι.app (i j)) (q j) := by
            rw [pushout.condition])
    have hcleg : (c' j).ι.app k = d ≫ (hsq j).isoPushout.inv := rfl
    have hd : pushout.inl ((Under.post D₁).obj k).hom (q j) ≫ d =
        c₁.ι.app k.right ≫ pushout.inl (c₁.ι.app (i j)) (q j) :=
      pushout.inl_desc _ _ _
    have hp₁ : (P₁.diag.obj k.right).hom ≫ c₁.ι.app k.right = f :=
      (P₁.ι.app k.right).w
    have hiso : pushout.inl (c₁.ι.app (i j)) (q j) ≫
        (hsq j).isoPushout.inv = (P₂.diag.obj j).hom := (hsq j).inl_isoPushout_inv
    rw [hcleg]
    dsimp only [s', a₂, t₁, t₂]
    calc
      ((P₁.diag.obj k.right).hom ≫
          pushout.inl ((Under.post D₁).obj k).hom (q j)) ≫
          (d ≫ (hsq j).isoPushout.inv) =
        (P₁.diag.obj k.right).hom ≫
          ((pushout.inl ((Under.post D₁).obj k).hom (q j) ≫ d) ≫
            (hsq j).isoPushout.inv) := by simp only [Category.assoc]
      _ = (P₁.diag.obj k.right).hom ≫
          ((c₁.ι.app k.right ≫ pushout.inl (c₁.ι.app (i j)) (q j)) ≫
            (hsq j).isoPushout.inv) :=
        congrArg (fun z ↦ (P₁.diag.obj k.right).hom ≫
          (z ≫ (hsq j).isoPushout.inv)) hd
      _ = ((P₁.diag.obj k.right).hom ≫ c₁.ι.app k.right) ≫
          (pushout.inl (c₁.ι.app (i j)) (q j) ≫
            (hsq j).isoPushout.inv) := by simp only [Category.assoc]
      _ = f ≫ (P₂.diag.obj j).hom := congrArg₂ (· ≫ ·) hp₁ hiso
  let inner (j : J₂) : ColimitPresentation (Under (i j)) (outer.diag.obj j) := by
    letI : Nonempty (Under (i j)) := IsFiltered.nonempty
    exact
      { diag := Under.lift (D' j) (s' j)
        ι := (Under.liftCocone (D' j) (s' j) (c' j) (a₂.app j) (hs' j)).ι
        isColimit := Under.isColimitLiftCocone (D' j) (s' j) (c' j)
          (a₂.app j) (hs' j) (hc' j) }
  have hfin (j : J₂) (k : Under (i j)) :
      IsFinitelyPresentable.{u} ((inner j).diag.obj k) := by
    apply CommRingCat.isFinitelyPresentable_under
    exact RingHom.FinitePresentation.comp
      (etaleMorphismProperty.pushout_inl _ _ (hq j)).finitePresentation
      (hP₁ k.right).finitePresentation
  letI (j : J₂) (k : Under (i j)) : IsFinitelyPresentable.{u} ((inner j).diag.obj k) :=
    hfin j k
  let total := outer.bind inner
  refine ⟨ColimitPresentation.Total inner, inferInstance, inferInstance, total, ?_⟩
  intro k
  exact etaleMorphismProperty.comp_mem _ _ (hP₁ k.2.right)
    (etaleMorphismProperty.pushout_inl _ _ (hq k.1))

/-- The composite of two ind-étale presentations, a presentation of the composite ring map. -/
noncomputable def comp {f : A →+* B} {g : B →+* C}
    (P : IndEtalePresentation f) (Q : IndEtalePresentation g) :
    IndEtalePresentation (g.comp f) := by
  apply ofMorphismInd
  exact etaleInd_comp P.toMorphismInd Q.toMorphismInd

/-- The presentation of the identity ring map by the one-object diagram. -/
def id (A : Type u) [CommRing A] : IndEtalePresentation (RingHom.id A) where
  Index := Discrete PUnit
  diagram := (Functor.const (Discrete PUnit)).obj (CommAlgCat.of A A)
  etale _ := by
    change Algebra.Etale A A
    infer_instance
  cocone := Limits.constCocone (Discrete PUnit) (CommAlgCat.of A A)
  isColimit := Limits.isColimitConstCocone (Discrete PUnit) (CommAlgCat.of A A)
  targetIso := Iso.refl _

/-- The presentation of an étale ring map by the one-object diagram. -/
def ofEtale (f : A →+* B) (hf : f.Etale) : IndEtalePresentation f := by
  letI : Algebra A B := f.toAlgebra
  letI : Algebra.Etale A B := hf.toAlgebra
  exact
    { Index := Discrete PUnit
      diagram := (Functor.const (Discrete PUnit)).obj (CommAlgCat.of A B)
      etale := fun _ ↦ by
        change Algebra.Etale A B
        infer_instance
      cocone := Limits.constCocone (Discrete PUnit) (CommAlgCat.of A B)
      isColimit := Limits.isColimitConstCocone (Discrete PUnit) (CommAlgCat.of A B)
      targetIso := Iso.refl _ }

end IndEtalePresentation

end WeilConjectures.Etale

namespace RingHom

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- A ring map is ind-étale if its target is a filtered colimit of étale algebras over its source. -/
def IsIndEtale (f : A →+* B) : Prop :=
  Nonempty (WeilConjectures.Etale.IndEtalePresentation f)

theorem isIndEtale_id (A : Type u) [CommRing A] : IsIndEtale (RingHom.id A) :=
  ⟨WeilConjectures.Etale.IndEtalePresentation.id A⟩

theorem Etale.isIndEtale {f : A →+* B} (hf : f.Etale) : IsIndEtale f :=
  ⟨WeilConjectures.Etale.IndEtalePresentation.ofEtale f hf⟩

theorem IsIndEtale.comp {f : A →+* B} {g : B →+* C}
    (hf : f.IsIndEtale) (hg : g.IsIndEtale) : (g.comp f).IsIndEtale := by
  obtain ⟨P⟩ := hf
  obtain ⟨Q⟩ := hg
  exact ⟨P.comp Q⟩

end RingHom


