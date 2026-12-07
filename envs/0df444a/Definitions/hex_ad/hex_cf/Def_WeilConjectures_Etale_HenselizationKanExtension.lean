-- Prove2me | Definitions.hex_ad.hex_cf.Def_WeilConjectures_Etale_HenselizationKanExtension
-- name    : WeilConjectures_Etale_HenselizationKanExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:56.290656+00:00
-- url     : https://prove2.me/theorems/adcf3728-0f41-5673-8196-bbc076389e1c
-- title:
--   The henselization of a pair as a pointwise Kan extension
-- statement:
--   For a commutative ring $R$ and an $R$-algebra $S$, `Henselization R S` is the value at $S$ of the pointwise left Kan extension of the inclusion of étale $R$-algebras into all $R$-algebras along itself: the colimit of the étale $R$-algebras $B$ with an $R$-algebra map $B\to S$. It is a commutative $R$-algebra; `algebraicHenselizationIsoOfIsColimit` identifies the project's algebraic henselization with the vertex of any colimit of this diagram (`henselizationIsoColim`).
-- source:
--   Stacks Project, Tag 0A02 (henselization of a pair); the Kan-extension presentation follows the pro-étale formalization blueprint (Bhatt–Scholze, §2.2); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization of a pair as a pointwise Kan extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale

open private targetUnder etaleForget LargeIndex largeDiagram algebraDiagram smallToLarge
  from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

variable {A : Type u} [CommRing A]

abbrev etaleAlgebraInclusion (A : Type u) [CommRing A] :
    (RingHom.toMorphismProperty RingHom.Etale).Under ⊤ (CommRingCat.of A) ⥤ CommAlgCat.{u} A :=
  MorphismProperty.Under.forget _ ⊤ (CommRingCat.of A) ⋙
    (commAlgCatEquivUnder (CommRingCat.of A)).inverse

private def targetUnderIso (T : Type u) [CommRing T] [Algebra A T] :
    (commAlgCatEquivUnder (CommRingCat.of A)).inverse.obj (targetUnder (algebraMap A T)) ≅
      CommAlgCat.of A T :=
  (commAlgCatEquivUnder (CommRingCat.of A)).unitIso.symm.app (CommAlgCat.of A T)

private noncomputable def largeIndexEquiv (T : Type u) [CommRing T] [Algebra A T] :
    LargeIndex (algebraMap A T) ≌
      CostructuredArrow (etaleAlgebraInclusion A) (CommAlgCat.of A T) :=
  (CostructuredArrow.post (etaleForget A) (commAlgCatEquivUnder (CommRingCat.of A)).inverse
    (targetUnder (algebraMap A T))).asEquivalence.trans
      (CostructuredArrow.mapIso (targetUnderIso T))

private noncomputable def largeIndexEquivDiagramIso (T : Type u) [CommRing T] [Algebra A T] :
    (largeIndexEquiv T).functor ⋙
        (CostructuredArrow.proj (etaleAlgebraInclusion A) (CommAlgCat.of A T) ⋙
          etaleAlgebraInclusion A) ≅
      largeDiagram (algebraMap A T) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp [largeIndexEquiv])

noncomputable def algebraicHenselizationIsoOfIsColimit (T : Type u) [CommRing T] [Algebra A T]
    {c : Cocone (CostructuredArrow.proj (etaleAlgebraInclusion A) (CommAlgCat.of A T) ⋙
      etaleAlgebraInclusion A)} (hc : IsColimit c) :
    algebraicHenselization (algebraMap A T) ≅ c.pt :=
  let eqv := (equivSmallModel (LargeIndex (algebraMap A T))).symm.trans (largeIndexEquiv T)
  IsColimit.coconePointsIsoOfNatIso (colimit.isColimit (algebraDiagram (algebraMap A T)))
    (hc.whiskerEquivalence eqv)
    (Functor.isoWhiskerLeft (smallToLarge _) (largeIndexEquivDiagramIso T).symm ≪≫
      (Functor.associator _ _ _).symm)

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

universe u₁ v₁ u₂ v₂ w u

variable (Q : MorphismProperty CommRingCat.{u}) (R : CommRingCat.{u})

noncomputable def underInclusion : MorphismProperty.Under Q ⊤ R ⥤ CommAlgCat R :=
  MorphismProperty.Under.forget _ _ _ ⋙ (commAlgCatEquivUnder R).inverse

abbrev etaleRingProp : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.Etale

theorem hasColimits_under {C : Type*} [Category C] [HasColimits C] (X : C) :
    HasColimits (Under X) := by
  constructor
  intro J _
  constructor
  intro K
  constructor
  constructor
  refine ⟨?_, ?_⟩
  · exact WithInitial.coconeEquiv.inverse.obj (colimit.cocone _)
  · apply WithInitial.isColimitEquiv.toFun
    apply IsColimit.ofIsoColimit _ (WithInitial.coconeEquiv.counitIso.app _).symm
    exact colimit.isColimit (WithInitial.liftFromUnder.obj K)

theorem essentiallySmall_costructuredArrow {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (S : C ⥤ D) (T : D)
    [EssentiallySmall.{w} C] [∀ (X : C), Small.{w} (S.obj X ⟶ T)] :
    EssentiallySmall.{w} (CostructuredArrow S T) := by
  obtain ⟨C', _, ⟨e⟩⟩ := EssentiallySmall.equiv_smallCategory (C := C)
  let eq : CostructuredArrow (e.inverse ⋙ S) T ⥤ CostructuredArrow S T :=
    Comma.map (F₂ := 𝟭 _) (Functor.rightUnitor _).inv (𝟙 _)
  have : eq.IsEquivalence := Comma.isEquivalenceMap _ _
  let f (x : CostructuredArrow (e.inverse ⋙ S) T) : Σ (X : C'), (S.obj (e.inverse.obj X) ⟶ T) :=
    ⟨x.1, x.3⟩
  have : Function.Injective f := by
    intro ⟨x, ⟨⟨⟩⟩, x3⟩ ⟨y, ⟨⟨⟩⟩, y3⟩ h
    obtain rfl : x = y := congr($(h).1)
    congr
    exact congr($(h).2)
  have : Small.{w} (CostructuredArrow (e.inverse ⋙ S) T) := small_of_injective this
  have : LocallySmall.{w} (CostructuredArrow (e.inverse ⋙ S) T) := by
    constructor
    intro X Y
    exact small_of_injective ((CostructuredArrow.proj _ _).map_injective)
  have := essentiallySmall_of_small_of_locallySmall (CostructuredArrow (e.inverse ⋙ S) T)
  apply essentiallySmall_of_fully_faithful.{w} (eq.asEquivalence.inverse)

attribute [local instance] essentiallySmall_costructuredArrow

instance essentiallySmall_etaleUnder :
    EssentiallySmall.{u, u, u + 1} (etaleRingProp.Under ⊤ R) := by
  apply _root_.essentiallySmall_of_le
  intro X Y f hf
  exact .of_finitePresentation hf.2

instance underInclusion_hasPointwiseLeftKanExtension (R : Type u) [CommRing R] :
    (underInclusion etaleRingProp (CommRingCat.of R)).HasPointwiseLeftKanExtension
    (underInclusion etaleRingProp (CommRingCat.of R)) := by
  dsimp [Functor.HasPointwiseLeftKanExtension]
  rintro _
  dsimp [Functor.HasPointwiseLeftKanExtensionAt]
  apply (config := {allowSynthFailures := true}) Limits.HasColimitsOfShape.has_colimit
  apply hasColimitsOfShape_of_essentiallySmall

def henselizationFunctor (R : Type u) [CommRing R] :
    (CommAlgCat R) ⥤ CommAlgCat R :=
  (underInclusion etaleRingProp (CommRingCat.of R)).leftKanExtension
    (underInclusion etaleRingProp (CommRingCat.of R))

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

set_option linter.dupNamespace false in

def Henselization : Type u := (henselizationFunctor R).obj (CommAlgCat.of R S)

instance henselization_commRing : CommRing (Henselization R S) := by
  unfold Henselization
  infer_instance

instance henselization_algebra : Algebra R (Henselization R S) := by
  unfold Henselization
  infer_instance

def henselizationIsoColim : CommAlgCat.of R (Henselization R S) ≅
    Limits.colimit ((CostructuredArrow.proj (underInclusion
    etaleRingProp (CommRingCat.of R)) (CommAlgCat.of R S)).comp (underInclusion
    etaleRingProp (CommRingCat.of R))) :=
  CategoryTheory.Functor.leftKanExtensionObjIsoColimit _ _ _

end WeilConjectures.Etale.Henselization


