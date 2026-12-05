-- Prove2me | Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
-- name    : FiniteFields_Etale_AlgebraicHenselization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:52:12.172443+00:00
-- url     : https://prove2.me/theorems/23a2b2f5-9e22-4b06-bf1e-0ce445664c8c
-- title:
--   Algebraic henselization of a ring map, as the filtered colimit of étale algebras over the base with a map to the target
-- statement:
--   Let $f:A\to C$ be a ring map. The étale $A$-algebras $E$ equipped with an $A$-algebra map $E\to C$ form a filtered category (it has finite colimits; a small model is used). The **algebraic henselization** `algebraicHenselization f` is the colimit of the corresponding diagram of $A$-algebras; it comes with an $A$-algebra map to $C$ (`algebraicHenselizationToTarget`).
--   - $A\to$ `algebraicHenselization f` is ind-étale, with an explicit presentation (`algebraicHenselization_isIndEtale`).
--   - Universal property: for $f:A\to B$, $g:B\to C$ ind-étale and $p:A\to D$ ind-étale, $B$-algebra maps $B\otimes_AD\to C$ correspond bijectively to $A$-algebra maps from $D$ to the algebraic henselization of $g\circ f$ (`algebraicHenselizationHomEquiv`).
--   - The construction is compatible with passing to a quotient $A/I$ (the remaining part of the file, used for henselian pairs).
--
--   **Formalization Note.** Most auxiliary declarations are private; the five instances on the class of étale ring maps (stability under composition and cobase change, identities, isomorphisms, cancellation) are named `etaleProperty_…`.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra (ind-étale algebras), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
import Definitions.hex_dc.hex_87.Def_FiniteFields_Etale_IndEtaleFlatness
import Definitions.hex_14.hex_d8.Def_FiniteFields_Etale_IndEtaleStructural

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Algebraic henselization of a ring map, as the filtered colimit of étale algebras over the base with a map to the target -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale

universe u

private def commAlgRingForgetIso (A : Type u) [CommRing A] :
    (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
        Under.forget (CommRingCat.of A) ≅
      forget₂ (CommAlgCat.{u} A) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private def etaleProperty : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.Etale

private abbrev EtaleAlg (A : Type u) [CommRing A] :=
  etaleProperty.Under ⊤ (CommRingCat.of A)

private theorem etale_right_of_comp
    {A E F : Type u} [CommRing A] [CommRing E] [CommRing F]
    (f : A →+* E) (g : E →+* F) (hf : f.Etale) (hgf : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.of_restrictScalars A E F

private instance etaleProperty_isStableUnderComposition : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance etaleProperty_isStableUnderCobaseChange : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance etaleProperty_containsIdentities : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance etaleProperty_respectsIso : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance etaleProperty_hasOfPrecompProperty : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

private instance etaleAlg_essentiallySmall (A : Type u) [CommRing A] :
    EssentiallySmall.{u} (EtaleAlg A) :=
  essentiallySmall_of_le
    (fun _ _ f hf ↦ RingHom.FiniteType.of_finitePresentation
      ((RingHom.Etale.iff_flat_and_formallyUnramified (f := f.hom)).mp hf).2.2)
    (CommRingCat.of A)

private instance etaleAlg_hasFiniteColimits (A : Type u) [CommRing A] :
    HasFiniteColimits (EtaleAlg A) := by
  infer_instance

private abbrev etaleForget (A : Type u) [CommRing A] :
    EtaleAlg A ⥤ Under (CommRingCat.of A) :=
  MorphismProperty.Under.forget etaleProperty ⊤ (CommRingCat.of A)

private instance etaleForget_preservesFiniteColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (etaleForget A) := by
  infer_instance

variable {A C : Type u} [CommRing A] [CommRing C]

private def targetUnder (f : A →+* C) : Under (CommRingCat.of A) :=
  Under.mk (CommRingCat.ofHom f)

private abbrev LargeIndex (f : A →+* C) :=
  CostructuredArrow (etaleForget A) (targetUnder f)

private instance largeIndex_essentiallySmall (f : A →+* C) :
    EssentiallySmall.{u} (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasInitial (f : A →+* C) : HasInitial (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasPushouts (f : A →+* C) : HasPushouts (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasFiniteColimits (f : A →+* C) :
    HasFiniteColimits (LargeIndex f) :=
  hasFiniteColimits_of_hasInitial_and_pushouts

private instance largeIndex_filtered (f : A →+* C) : IsFiltered (LargeIndex f) :=
  IsFiltered.of_hasFiniteColimits _

private abbrev SmallIndex (f : A →+* C) : Type u := SmallModel (LargeIndex f)

private instance smallIndex_filtered (f : A →+* C) : IsFiltered (SmallIndex f) :=
  IsFiltered.of_equivalence (equivSmallModel (LargeIndex f))

private abbrev smallToLarge (f : A →+* C) : SmallIndex f ⥤ LargeIndex f :=
  (equivSmallModel (LargeIndex f)).inverse

private abbrev largeToSmall (f : A →+* C) : LargeIndex f ⥤ SmallIndex f :=
  (equivSmallModel (LargeIndex f)).functor

private abbrev largeDiagram (f : A →+* C) : LargeIndex f ⥤ CommAlgCat.{u} A :=
  CostructuredArrow.proj (etaleForget A) (targetUnder f) ⋙ etaleForget A ⋙
    (commAlgCatEquivUnder (CommRingCat.of A)).inverse

private abbrev underDiagram (f : A →+* C) : SmallIndex f ⥤ Under (CommRingCat.of A) :=
  smallToLarge f ⋙ CostructuredArrow.proj (etaleForget A) (targetUnder f) ⋙ etaleForget A

private def underTargetCocone (f : A →+* C) : Cocone (underDiagram f) where
  pt := targetUnder f
  ι :=
    { app := fun j ↦ (smallToLarge f).obj j |>.hom
      naturality := fun i j g ↦ by
        change
          (etaleForget A).map ((smallToLarge f).map g).left ≫
              ((smallToLarge f).obj j).hom =
            ((smallToLarge f).obj i).hom ≫ 𝟙 (targetUnder f)
        rw [Category.comp_id]
        exact CostructuredArrow.w ((smallToLarge f).map g) }

private abbrev algebraDiagram (f : A →+* C) : SmallIndex f ⥤ CommAlgCat.{u} A :=
  smallToLarge f ⋙ largeDiagram f

private abbrev algebraTargetCocone (f : A →+* C) : Cocone (algebraDiagram f) :=
  (commAlgCatEquivUnder (CommRingCat.of A)).inverse.mapCocone (underTargetCocone f)

/-- The algebraic henselization of `f : A →+* C`: the filtered colimit of the étale `A`-algebras with an `A`-algebra map to `C`. -/
noncomputable def algebraicHenselization (f : A →+* C) : CommAlgCat.{u} A :=
  colimit (algebraDiagram f)

private abbrev HensCarrier (f : A →+* C) : Type u := algebraicHenselization f

private def largeComparisonIso (f : A →+* C) :
    largeDiagram f ≅ largeToSmall f ⋙ algebraDiagram f :=
  (Functor.leftUnitor (largeDiagram f)).symm ≪≫
    Functor.isoWhiskerRight (equivSmallModel (LargeIndex f)).unitIso (largeDiagram f) ≪≫
    Functor.associator (largeToSmall f) (smallToLarge f) (largeDiagram f)

private def largeCocone (f : A →+* C) : Cocone (largeDiagram f) :=
  (Cocone.precompose (largeComparisonIso f).hom).obj
    ((colimit.cocone (algebraDiagram f)).whisker (largeToSmall f))

private def henselizationToTarget (f : A →+* C) : HensCarrier f →+* C :=
  by
    letI := f.toAlgebra
    exact (colimit.desc (algebraDiagram f) (algebraTargetCocone f)).hom.toRingHom

/-- The canonical `A`-algebra map from the algebraic henselization of `f` to `C`. -/
def algebraicHenselizationToTarget (f : A →+* C) :
    letI := f.toAlgebra
    algebraicHenselization f ⟶ CommAlgCat.of A C := by
  letI := f.toAlgebra
  exact colimit.desc (algebraDiagram f) (algebraTargetCocone f)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private lemma largeCocone_ι_toTarget (f : A →+* C) (X : LargeIndex f) :
    letI := f.toAlgebra
    (largeCocone f).ι.app X ≫ algebraicHenselizationToTarget f =
      (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map X.hom := by
  letI := f.toAlgebra
  let η := (equivSmallModel (LargeIndex f)).unitIso.hom.app X
  let j := (largeToSmall f).obj X
  have hdesc := colimit.ι_desc (algebraTargetCocone f) j
  have hw : (largeDiagram f).map η ≫
        (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map ((smallToLarge f).obj j).hom =
      (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map X.hom := by
    change (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map
          ((etaleForget A).map η.left) ≫
        (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map
          ((smallToLarge f).obj j).hom = _
    rw [← Functor.map_comp]
    exact congrArg (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map
      (CostructuredArrow.w η)
  ext x
  have hdesc_x := congrArg
    (fun q : (algebraDiagram f).obj j ⟶ CommAlgCat.of A C ↦
      q.hom (((largeDiagram f).map η).hom x)) hdesc
  have hw_x := congrArg
    (fun q : (largeDiagram f).obj X ⟶ CommAlgCat.of A C ↦ q.hom x) hw
  exact hdesc_x.trans hw_x

private def henselizationPresentation (f : A →+* C) :
    WeilConjectures.Etale.IndEtalePresentation (algebraMap A (HensCarrier f)) where
  Index := SmallIndex f
  diagram := algebraDiagram f
  etale := fun j ↦ by
    change ((smallToLarge f).obj j).left.hom.hom.Etale
    exact ((smallToLarge f).obj j).left.prop
  cocone := colimit.cocone (algebraDiagram f)
  isColimit := colimit.isColimit (algebraDiagram f)
  targetIso := by
    rw [toAlgebra_algebraMap]
    exact Iso.refl _

theorem algebraicHenselization_isIndEtale (f : A →+* C) :
    (algebraMap A (HensCarrier f)).IsIndEtale :=
  ⟨henselizationPresentation f⟩

variable {D : Type u} [CommRing D]

private abbrev presentationStage (p : A →+* D)
    (P : WeilConjectures.Etale.IndEtalePresentation p) (j : P.Index) : EtaleAlg A :=
  MorphismProperty.Under.mk ⊤
    ((commAlgCatEquivUnder (CommRingCat.of A)).functor.obj (P.diagram.obj j)).hom (by
      change (algebraMap A (P.diagram.obj j)).Etale
      exact RingHom.etale_algebraMap.mpr (P.etale j))

private def presentationFactorFunctor (f : A →+* C) (p : A →+* D)
    (P : WeilConjectures.Etale.IndEtalePresentation p) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    (CommAlgCat.of A D ⟶ CommAlgCat.of A C) → (P.Index ⥤ LargeIndex f) := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  intro g
  let stageMap (j : P.Index) : (etaleForget A).obj (presentationStage p P j) ⟶ targetUnder f :=
    CategoryTheory.Under.homMk
      (CommRingCat.ofHom (P.cocone.ι.app j ≫ P.targetIso.hom ≫ g).hom.toRingHom)
      (by
        ext x
        exact (P.cocone.ι.app j ≫ P.targetIso.hom ≫ g).hom.commutes x)
  let stageHom {i j : P.Index} (q : i ⟶ j) :
      (etaleForget A).obj (presentationStage p P i) ⟶
        (etaleForget A).obj (presentationStage p P j) :=
    CategoryTheory.Under.homMk
      (CommRingCat.ofHom (P.diagram.map q).hom.toRingHom) (by
        ext x
        exact (P.diagram.map q).hom.commutes x)
  exact
    { obj := fun j ↦ CostructuredArrow.mk (stageMap j)
      map := fun {i j} q ↦ CostructuredArrow.homMk
        (MorphismProperty.Under.Hom.mk (stageHom q) trivial)
        (by
          apply CategoryTheory.Under.UnderMorphism.ext
          ext x
          apply congrArg g.hom
          apply congrArg P.targetIso.hom.hom
          have hq : P.diagram.map q ≫ P.cocone.ι.app j = P.cocone.ι.app i :=
            P.cocone.w q
          have hx := congrArg
            (fun h : P.diagram.obj i ⟶ P.cocone.pt ↦ h.hom x) hq
          change ((P.cocone.ι.app j).hom ((P.diagram.map q).hom x) =
            (P.cocone.ι.app i).hom x)
          exact hx)
      map_id := fun j ↦ by
        apply CostructuredArrow.hom_ext
        apply MorphismProperty.Under.Hom.ext
        ext x
        change (P.diagram.map (𝟙 j)).hom x = x
        exact congr($(P.diagram.map_id j).hom x)
      map_comp := fun q r ↦ by
        apply CostructuredArrow.hom_ext
        apply MorphismProperty.Under.Hom.ext
        ext x
        change (P.diagram.map (q ≫ r)).hom x =
          (P.diagram.map r).hom ((P.diagram.map q).hom x)
        exact congr($(P.diagram.map_comp q r).hom x) }

private def presentationFactorIso (f : A →+* C) (p : A →+* D)
    (P : WeilConjectures.Etale.IndEtalePresentation p) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    (g : CommAlgCat.of A D ⟶ CommAlgCat.of A C) →
      P.diagram ≅ presentationFactorFunctor f p P g ⋙ largeDiagram f := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  intro g
  exact NatIso.ofComponents
    (fun j ↦ (commAlgCatEquivUnder (CommRingCat.of A)).unitIso.app (P.diagram.obj j))
    (fun {i j} q ↦ by
      exact (commAlgCatEquivUnder (CommRingCat.of A)).unitIso.hom.naturality
        (P.diagram.map q))

private def homForward (f : A →+* C) (p : A →+* D) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    (CommAlgCat.of A D ⟶ algebraicHenselization f) →
      (CommAlgCat.of A D ⟶ CommAlgCat.of A C) := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  exact fun h ↦ h ≫ algebraicHenselizationToTarget f

private def homBackwardOfPresentation (f : A →+* C) (p : A →+* D)
    (P : WeilConjectures.Etale.IndEtalePresentation p) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    (CommAlgCat.of A D ⟶ CommAlgCat.of A C) →
      (CommAlgCat.of A D ⟶ algebraicHenselization f) := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  intro g
  let K := presentationFactorFunctor f p P g
  let c : Cocone P.diagram :=
    (Cocone.precompose (presentationFactorIso f p P g).hom).obj
      ((largeCocone f).whisker K)
  exact P.targetIso.inv ≫ P.isColimit.desc c

private def homBackward (f : A →+* C) (p : A →+* D) (hp : p.IsIndEtale) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    (CommAlgCat.of A D ⟶ CommAlgCat.of A C) →
      (CommAlgCat.of A D ⟶ algebraicHenselization f) :=
  homBackwardOfPresentation f p (Classical.choice hp)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem homForward_homBackward_ofPresentation (f : A →+* C) (p : A →+* D)
    (P : WeilConjectures.Etale.IndEtalePresentation p) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    Function.RightInverse (homBackwardOfPresentation f p P) (homForward f p) := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  intro g
  apply (cancel_epi P.targetIso.hom).1
  apply P.isColimit.hom_ext
  intro j
  simp [homForward, homBackwardOfPresentation, largeCocone_ι_toTarget,
    presentationFactorIso, presentationFactorFunctor]
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private lemma exists_small_factor_over_target (f : A →+* C) (X : LargeIndex f)
    (r : (largeDiagram f).obj X ⟶ algebraicHenselization f)
    (hr : letI := f.toAlgebra
      r ≫ algebraicHenselizationToTarget f =
        (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map X.hom) :
    ∃ (j : SmallIndex f) (q : (largeDiagram f).obj X ⟶ (algebraDiagram f).obj j),
      q ≫ colimit.ι (algebraDiagram f) j = r ∧
        q ≫ (algebraTargetCocone f).ι.app j =
          (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map X.hom := by
  letI := f.toAlgebra
  let E := commAlgCatEquivUnder (CommRingCat.of A)
  let H : CommAlgCat.{u} A ⥤ CommRingCat.{u} :=
    E.functor ⋙ Under.forget (CommRingCat.of A)
  let U : CommAlgCat.{u} A ⥤ CommRingCat.{u} :=
    forget₂ (CommAlgCat.{u} A) CommRingCat.{u}
  let F : SmallIndex f ⥤ CommRingCat.{u} := algebraDiagram f ⋙ U
  let c : Cocone F := U.mapCocone (colimit.cocone (algebraDiagram f))
  letI : PreservesColimit (algebraDiagram f) H := inferInstance
  letI : PreservesColimit (algebraDiagram f) U :=
    preservesColimit_of_natIso (algebraDiagram f) (commAlgRingForgetIso A)
  let hc : IsColimit c := isColimitOfPreserves U (colimit.isColimit (algebraDiagram f))
  let sourceMap : CommRingCat.of A ⟶ U.obj ((largeDiagram f).obj X) :=
    (E.functor.obj ((largeDiagram f).obj X)).hom
  let α : (Functor.const (SmallIndex f)).obj (CommRingCat.of A) ⟶ F :=
    { app := fun j ↦ (E.functor.obj ((algebraDiagram f).obj j)).hom
      naturality := fun i j q ↦ (E.functor.map ((algebraDiagram f).map q)).w.symm }
  have hfp : sourceMap.hom.FinitePresentation := by
    change X.left.hom.hom.FinitePresentation
    exact X.left.prop.finitePresentation
  have hbase : ∀ j, sourceMap ≫ U.map r = α.app j ≫ c.ι.app j := by
    intro j
    exact (E.functor.map r).w.trans (E.functor.map (colimit.ι (algebraDiagram f) j)).w.symm
  obtain ⟨j, q, hqA, hq⟩ :=
    RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      (R := CommRingCat.of A) (F := F) (α := α) (f := sourceMap) (c := c)
      hc hfp (U.map r) hbase
  let S : CommAlgCat.{u} A := (largeDiagram f).obj X
  let T : CommAlgCat.{u} A := (algebraDiagram f).obj j
  letI : Algebra A S := S.algebra
  letI : Algebra A T := T.algebra
  let qRing : S →+* T := q.hom
  let qAlgHom : S →ₐ[A] T :=
      { toRingHom := qRing
        commutes' := fun x ↦ by
          have hx := congrArg (fun z : CommRingCat.of A ⟶ F.obj j ↦ z.hom x) hqA
          exact hx }
  let qAlg : CommAlgCat.of A S ⟶ CommAlgCat.of A T := CommAlgCat.ofHom qAlgHom
  have hfactor : qAlg ≫ colimit.ι (algebraDiagram f) j = r := by
    apply U.map_injective
    exact hq.symm
  refine ⟨j, qAlg, hfactor, ?_⟩
  ext x
  have hdesc_x := congrArg
    (fun z : (algebraDiagram f).obj j ⟶ CommAlgCat.of A C ↦ z.hom (qAlg.hom x))
    (colimit.ι_desc (algebraTargetCocone f) j)
  have hfactor_x := congrArg
    (fun z : (largeDiagram f).obj X ⟶ algebraicHenselization f ↦ z.hom x) hfactor
  have hr_x := congrArg
    (fun z : (largeDiagram f).obj X ⟶ CommAlgCat.of A C ↦ z.hom x) hr
  exact hdesc_x.symm.trans (congrArg (algebraicHenselizationToTarget f).hom hfactor_x |>.trans hr_x)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private lemma largeCocone_smallToLarge (f : A →+* C) (j : SmallIndex f) :
    (largeCocone f).ι.app ((smallToLarge f).obj j) =
      colimit.ι (algebraDiagram f) j := by
  let e := equivSmallModel (LargeIndex f)
  change (largeDiagram f).map (e.unitIso.hom.app (e.inverse.obj j)) ≫
      colimit.ι (algebraDiagram f) (e.functor.obj (e.inverse.obj j)) =
    colimit.ι (algebraDiagram f) j
  have hw := colimit.w (algebraDiagram f) (e.counitIso.hom.app j)
  change (largeDiagram f).map (e.inverse.map (e.counitIso.hom.app j)) ≫
      colimit.ι (algebraDiagram f) j =
    colimit.ι (algebraDiagram f) (e.functor.obj (e.inverse.obj j)) at hw
  rw [← hw]
  rw [← Category.assoc]
  change (largeDiagram f).map
      (e.unitIso.hom.app (e.inverse.obj j) ≫
        e.inverse.map (e.counitIso.hom.app j)) ≫ _ = _
  rw [e.unit_inverse_comp]
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private lemma eq_largeCocone_ι_of_over_target (f : A →+* C) (X : LargeIndex f)
    (r : (largeDiagram f).obj X ⟶ algebraicHenselization f)
    (hr : letI := f.toAlgebra
      r ≫ algebraicHenselizationToTarget f =
        (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map X.hom) :
    r = (largeCocone f).ι.app X := by
  letI := f.toAlgebra
  obtain ⟨j, q, hq, hqC⟩ := exists_small_factor_over_target f X r hr
  let E := commAlgCatEquivUnder (CommRingCat.of A)
  let Y : LargeIndex f := (smallToLarge f).obj j
  let qUnder : (etaleForget A).obj X.left ⟶ (etaleForget A).obj Y.left :=
    E.functor.map q
  have hqUnder : qUnder ≫ Y.hom = X.hom := by
    have hmap := congrArg E.functor.map hqC
    change qUnder ≫ Y.hom = X.hom at hmap
    exact hmap
  let qEtale : X.left ⟶ Y.left :=
    MorphismProperty.Under.Hom.mk qUnder trivial
  let qLarge : X ⟶ Y := CostructuredArrow.homMk qEtale hqUnder
  have hqDiagram : (largeDiagram f).map qLarge = q := by
    ext x
    rfl
  calc
    r = q ≫ colimit.ι (algebraDiagram f) j := hq.symm
    _ = q ≫ (largeCocone f).ι.app Y := by rw [largeCocone_smallToLarge]
    _ = (largeDiagram f).map qLarge ≫ (largeCocone f).ι.app Y := by rw [hqDiagram]
    _ = (largeCocone f).ι.app X := (largeCocone f).w qLarge

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private lemma presentationFactorCocone_ι_homForward (f : A →+* C) (p : A →+* D)
    (P : WeilConjectures.Etale.IndEtalePresentation p)
    (h : letI := p.toAlgebra
      letI := f.toAlgebra
      CommAlgCat.of A D ⟶ algebraicHenselization f) (j : P.Index) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    let g := homForward f p h
    let K := presentationFactorFunctor f p P g
    (presentationFactorIso f p P g).hom.app j ≫
        (largeCocone f).ι.app (K.obj j) =
      P.cocone.ι.app j ≫ P.targetIso.hom ≫ h := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  let g := homForward f p h
  let K := presentationFactorFunctor f p P g
  let i := (presentationFactorIso f p P g).app j
  let X : LargeIndex f := K.obj j
  let r : (largeDiagram f).obj X ⟶ algebraicHenselization f :=
    i.inv ≫ P.cocone.ι.app j ≫ P.targetIso.hom ≫ h
  have hr : r ≫ algebraicHenselizationToTarget f =
      (commAlgCatEquivUnder (CommRingCat.of A)).inverse.map X.hom := by
    ext x
    rfl
  have hcanonical := eq_largeCocone_ι_of_over_target f X r hr
  change i.hom ≫ (largeCocone f).ι.app X =
    P.cocone.ι.app j ≫ P.targetIso.hom ≫ h
  rw [← hcanonical]
  simp [r]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem homBackward_homForward_ofPresentation (f : A →+* C) (p : A →+* D)
    (P : WeilConjectures.Etale.IndEtalePresentation p) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    Function.LeftInverse (homBackwardOfPresentation f p P) (homForward f p) := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  intro h
  apply (cancel_epi P.targetIso.hom).1
  apply P.isColimit.hom_ext
  intro j
  simpa [homBackwardOfPresentation] using
    presentationFactorCocone_ι_homForward f p P h j

variable {B : Type u} [CommRing B]

private def tensorRestrictHomEquiv (f : A →+* B) (g : B →+* C) (p : A →+* D) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := p.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    ((B ⊗[A] D) →ₐ[B] C) ≃ (D →ₐ[A] C) := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := p.toAlgebra
  letI : Algebra A C := (g.comp f).toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact
    { toFun := fun k ↦
        (k.restrictScalars A).comp Algebra.TensorProduct.includeRight
      invFun := fun k ↦
        Algebra.TensorProduct.lift (Algebra.ofId B C) k (fun _ _ ↦ Commute.all _ _)
      left_inv := fun k ↦ by
        ext
        all_goals simp
      right_inv := fun k ↦ by
        ext
        simp }

private noncomputable def coreHenselizationHomEquiv (f : A →+* C) (p : A →+* D)
    (hp : p.IsIndEtale) :
    letI := p.toAlgebra
    letI := f.toAlgebra
    (D →ₐ[A] C) ≃ (D →ₐ[A] HensCarrier f) := by
  letI := p.toAlgebra
  letI := f.toAlgebra
  exact
    { toFun := fun g ↦ (homBackward f p hp (CommAlgCat.ofHom g)).hom
      invFun := fun h ↦ (homForward f p (CommAlgCat.ofHom h)).hom
      left_inv := fun g ↦ by
        have h := homForward_homBackward_ofPresentation f p (Classical.choice hp)
          (CommAlgCat.ofHom g)
        exact congrArg CommAlgCat.Hom.hom h
      right_inv := fun h ↦ by
        have h' := homBackward_homForward_ofPresentation f p (Classical.choice hp)
          (CommAlgCat.ofHom h)
        exact congrArg CommAlgCat.Hom.hom h' }

private def algHomChangeSourceAlgebra {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T]
    (P P' : Algebra R S) (Q : Algebra R T)
    (hP : P'.algebraMap = P.algebraMap)
    (h : @AlgHom R S T _ _ _ P Q) : @AlgHom R S T _ _ _ P' Q where
  toRingHom := @AlgHom.toRingHom R S T _ _ _ P Q h
  commutes' := fun r ↦ by
    change h (P'.algebraMap r) = Q.algebraMap r
    rw [hP]
    exact @AlgHom.commutes' R S T _ _ _ P Q h r

private def algHomChangeTargetAlgebra {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T]
    (P : Algebra R S) (Q Q' : Algebra R T)
    (hQ : Q'.algebraMap = Q.algebraMap)
    (h : @AlgHom R S T _ _ _ P Q) : @AlgHom R S T _ _ _ P Q' where
  toRingHom := @AlgHom.toRingHom R S T _ _ _ P Q h
  commutes' := fun r ↦ by
    change h (P.algebraMap r) = Q'.algebraMap r
    rw [hQ]
    exact @AlgHom.commutes' R S T _ _ _ P Q h r

private noncomputable def coreHenselizationHomEquivAtAlgebraMap
    [Algebra A D] (f : A →+* C) (hp : (algebraMap A D).IsIndEtale) :
    letI := f.toAlgebra
    (D →ₐ[A] C) ≃ (D →ₐ[A] HensCarrier f) := by
  letI := f.toAlgebra
  let P : Algebra A D := inferInstance
  let P' : Algebra A D := (P.algebraMap).toAlgebra
  let QC : Algebra A C := inferInstance
  let QH : Algebra A (HensCarrier f) := inferInstance
  have hP : P'.algebraMap = P.algebraMap := rfl
  let toP_C := algHomChangeSourceAlgebra P P' QC hP
  let fromP_C := algHomChangeSourceAlgebra P' P QC hP.symm
  let toP_H := algHomChangeSourceAlgebra P P' QH hP
  let fromP_H := algHomChangeSourceAlgebra P' P QH hP.symm
  let e := coreHenselizationHomEquiv f P.algebraMap hp
  exact
    { toFun := fun h ↦ fromP_H (e (toP_C h))
      invFun := fun h ↦ fromP_C (e.symm (toP_H h))
      left_inv := fun h ↦ by
        apply DFunLike.ext _ _
        intro x
        change (e.symm (e (toP_C h))) x = (toP_C h) x
        exact congrArg (fun k ↦ k x) (e.left_inv (toP_C h))
      right_inv := fun h ↦ by
        apply DFunLike.ext _ _
        intro x
        change (e (e.symm (toP_H h))) x = (toP_H h) x
        exact congrArg (fun k ↦ k x) (e.right_inv (toP_H h)) }

/-- Universal property of the algebraic henselization with respect to ind-étale `A`-algebras. -/
noncomputable def algebraicHenselizationHomEquiv (f : A →+* B) (g : B →+* C)
    (_hg : g.IsIndEtale) (p : A →+* D) (hp : p.IsIndEtale) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := p.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    ((B ⊗[A] D) →ₐ[B] C) ≃ (D →ₐ[A] HensCarrier (g.comp f)) := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := p.toAlgebra
  letI : Algebra A C := (g.comp f).toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (tensorRestrictHomEquiv f g p).trans
    (coreHenselizationHomEquiv (g.comp f) p hp)

namespace QuotientImplementation

private theorem ker_tensorQuotientComparison
    (I : Ideal A) {C B : Type u} [CommRing C] [CommRing B] [Algebra A C]
    [Algebra (A ⧸ I) B] [Algebra A B] [IsScalarTower A (A ⧸ I) B]
    (E : (A ⧸ I) ⊗[A] C ≃ₐ[A ⧸ I] B) :
    RingHom.ker
        (((E.toAlgHom.restrictScalars A).comp
          Algebra.TensorProduct.includeRight).toRingHom) =
      I.map (algebraMap A C) := by
  ext x
  rw [RingHom.mem_ker]
  change E (1 ⊗ₜ[A] x) = 0 ↔ _
  rw [← map_zero E, E.injective.eq_iff,
    ← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    ← map_zero (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I),
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).injective.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

set_option maxHeartbeats 800000 in

private theorem ker_localizationLift
    (I : Ideal A) {C₀ C B : Type u} [CommRing C₀] [CommRing C] [CommRing B]
    [Algebra A C₀] [Algebra C₀ C] [Algebra A C] [Algebra A B]
    [IsScalarTower A C₀ C]
    (j : C₀) [IsLocalization (Submonoid.powers j) C]
    (g₀ : C₀ →ₐ[A] B) (hj : IsUnit (g₀ j))
    (hker₀ : RingHom.ker g₀.toRingHom = I.map (algebraMap A C₀)) :
    let g : C →ₐ[A] B :=
      IsLocalization.liftAlgHom (M := Submonoid.powers j)
        (f := g₀) (fun y ↦
          (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
            Submonoid.powers_le.mpr hj) y.property)
    RingHom.ker g.toRingHom = I.map (algebraMap A C) := by
  let g : C →ₐ[A] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers j)
      (f := g₀) (fun y ↦
        (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
          Submonoid.powers_le.mpr hj) y.property)
  have hmap : I.map (algebraMap A C) =
      (I.map (algebraMap A C₀)).map (algebraMap C₀ C) := by
    rw [Ideal.map_map, IsScalarTower.algebraMap_eq A C₀ C]
  have hgmap (x : C₀) : g (algebraMap C₀ C x) = g₀ x := by
    exact IsLocalization.lift_eq _ _
  ext z
  constructor
  · intro hz
    rw [RingHom.mem_ker] at hz
    change g z = 0 at hz
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers j) z
    rw [hmap, IsLocalization.mem_map_algebraMap_iff (Submonoid.powers j)]
    refine ⟨⟨⟨r, ?_⟩, s⟩, hrs⟩
    rw [← hker₀, RingHom.mem_ker]
    change g₀ r = 0
    have := congrArg g hrs
    rw [map_mul, hz, zero_mul, hgmap] at this
    simpa only [Prod.fst, Prod.snd] using this.symm
  · intro hz
    rw [hmap, IsLocalization.mem_map_algebraMap_iff (Submonoid.powers j)] at hz
    obtain ⟨⟨⟨r, hr⟩, s⟩, hrs⟩ := hz
    rw [RingHom.mem_ker]
    change g z = 0
    have hrs' := congrArg g hrs
    rw [map_mul, hgmap, hgmap] at hrs'
    have hgr : g₀ r = 0 := by
      have : r ∈ RingHom.ker g₀.toRingHom := by
        rw [hker₀]
        exact hr
      exact this
    rw [hgr] at hrs'
    have hsunit : IsUnit (g₀ (s : C₀)) :=
      (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
        Submonoid.powers_le.mpr hj) s.property
    exact (IsUnit.mul_left_eq_zero hsunit).mp hrs'

private theorem exists_etalePresentationLift
    (I : Ideal A) {B : Type u} [CommRing B] (f : A ⧸ I →+* B) (hf : f.Etale) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : C →+* B),
      Algebra.Etale A C ∧ Function.Surjective g ∧
        g.comp (algebraMap A C) = f.comp (Ideal.Quotient.mk I) ∧
        RingHom.ker g = I.map (algebraMap A C) := by
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  letI : Algebra (A ⧸ I) B := f.toAlgebra
  letI : Algebra A B := (f.comp q).toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : Algebra.Etale (A ⧸ I) B := hf.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 0 (A ⧸ I) B :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  obtain ⟨ι, σ, finσ, finι, P, hP⟩ := hstd.out
  letI : P.HasCoeffs A := ⟨fun x _ ↦ Ideal.Quotient.mk_surjective x⟩
  let C₀ : Type u := P.ModelOfHasCoeffs A
  let preP₀ : Algebra.PreSubmersivePresentation A C₀ ι σ :=
    P.toPreSubmersivePresentation.ofHasCoeffs A
  let j : C₀ := preP₀.jacobian
  let C : Type u := Localization.Away j
  let locP : Algebra.PreSubmersivePresentation C₀ C Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway C j
  let pre : Algebra.PreSubmersivePresentation A C (Unit ⊕ ι) (Unit ⊕ σ) :=
    locP.comp preP₀
  let full : Algebra.SubmersivePresentation A C (Unit ⊕ ι) (Unit ⊕ σ) :=
    { __ := pre
      jacobian_isUnit := by
        rw [show pre.jacobian = preP₀.jacobian • locP.jacobian from
          Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian locP preP₀]
        rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
        rw [Algebra.smul_def preP₀.jacobian]
        change IsUnit (algebraMap C₀ C j * algebraMap C₀ C j)
        exact (IsLocalization.Away.algebraMap_isUnit (S := C) j).mul
          (IsLocalization.Away.algebraMap_isUnit (S := C) j) }
  have hdim : full.dimension = 0 := by
    rw [show full.dimension = locP.dimension + preP₀.dimension from
      Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension locP preP₀]
    have hloc : locP.dimension = 0 := by simp [Algebra.Presentation.dimension]
    have hbase : preP₀.dimension = 0 := by
      change Nat.card ι - Nat.card σ = 0
      simpa [Algebra.Presentation.dimension] using hP
    rw [hloc, hbase, add_zero]
  letI : Algebra.IsStandardSmoothOfRelativeDimension 0 A C :=
    full.isStandardSmoothOfRelativeDimension hdim
  letI : Algebra.Etale A C := inferInstance
  let E : (A ⧸ I) ⊗[A] C₀ ≃ₐ[A ⧸ I] B :=
    P.toPresentation.tensorModelOfHasCoeffsEquiv A
  let g₀ : C₀ →ₐ[A] B :=
    (E.toAlgHom.restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hker₀ : RingHom.ker g₀.toRingHom = I.map (algebraMap A C₀) :=
    ker_tensorQuotientComparison I E
  have hj₀ : j = Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs A) := by
    classical
    letI : Fintype σ := Fintype.ofFinite σ
    change preP₀.jacobian = algebraMap (MvPolynomial ι A) C₀ preP₀.jacobiMatrix.det
    exact Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det preP₀
  have hj : g₀ j = P.jacobian := by
    rw [hj₀]
    change E (1 ⊗ₜ[A] Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs A)) = _
    rw [Algebra.Presentation.tensorModelOfHasCoeffsEquiv_tmul,
      Algebra.SubmersivePresentation.aeval_jacobianOfHasCoeffs]
    rw [map_one, one_mul]
  have hjunit : IsUnit (g₀ j) := hj ▸ P.jacobian_isUnit
  let g : C →ₐ[A] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers j)
      (f := g₀) (fun y ↦
        (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
          Submonoid.powers_le.mpr hjunit) y.property)
  have hg₀ : Function.Surjective g₀ :=
    E.surjective.comp (Algebra.TensorProduct.includeRight_surjective
      C₀ Ideal.Quotient.mk_surjective)
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨c₀, rfl⟩ := hg₀ b
    refine ⟨algebraMap C₀ C c₀, ?_⟩
    exact IsLocalization.lift_eq _ _
  have hcompat : g.toRingHom.comp (algebraMap A C) =
      f.comp (Ideal.Quotient.mk I) := by
    ext a
    change g (algebraMap A C a) = f (Ideal.Quotient.mk I a)
    rw [g.commutes]
    rfl
  have hker : RingHom.ker g.toRingHom = I.map (algebraMap A C) :=
    ker_localizationLift I j g₀ hjunit hker₀
  exact ⟨C, inferInstance, inferInstance, g.toRingHom, inferInstance, hg, hcompat, hker⟩

private noncomputable def presentationTargetCocone
    {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    (P : IndEtalePresentation f) :
    letI := f.toAlgebra
    Cocone P.diagram := by
  letI := f.toAlgebra
  exact P.cocone.extend P.targetIso.hom

private noncomputable def presentationTargetIsColimit
    {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    (P : IndEtalePresentation f) :
    letI := f.toAlgebra
    IsColimit (presentationTargetCocone P) := by
  letI := f.toAlgebra
  exact IsColimit.extendIso P.targetIso.hom P.isColimit

private def commAlgForgetIso (R : Type u) [CommRing R] :
    (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
        Under.forget (CommRingCat.of R) ⋙ forget CommRingCat.{u} ≅
      forget (CommAlgCat.{u} R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private noncomputable def presentationTargetUnderlyingIsColimit
    {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    (P : IndEtalePresentation f) :
    letI := f.toAlgebra
    IsColimit ((forget (CommAlgCat R)).mapCocone (presentationTargetCocone P)) := by
  letI := f.toAlgebra
  let H : CommAlgCat.{u} R ⥤ Type u :=
    (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
      Under.forget (CommRingCat.of R) ⋙ forget CommRingCat.{u}
  let U : CommAlgCat.{u} R ⥤ Type u := forget (CommAlgCat.{u} R)
  letI : PreservesColimit P.diagram H := inferInstance
  letI : PreservesColimit P.diagram U :=
    preservesColimit_of_natIso P.diagram (commAlgForgetIso R)
  exact isColimitOfPreserves U (presentationTargetIsColimit P)

section D0Adjunction

variable (I : Ideal A)
variable {B C : Type u} [CommRing B] [CommRing C]
variable (p : A ⧸ I →+* B) (hp : p.IsIndEtale)

private noncomputable def quotientTensorMap (r : A →+* C) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    letI := r.toAlgebra
    letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (C →ₐ[A] B) → ((A ⧸ I) ⊗[A] C →ₐ[A ⧸ I] B) := by
  letI := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  letI := r.toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro k
  exact Algebra.TensorProduct.lift (Algebra.ofId (A ⧸ I) B) k
    (fun _ _ ↦ Commute.all _ _)

private noncomputable def liftToHenselization
    (r : A →+* C) (hC : r.IsIndEtale) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    letI := r.toAlgebra
    (C →ₐ[A] B) →
      (C →ₐ[A] algebraicHenselization (p.comp (Ideal.Quotient.mk I))) := by
  letI := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  letI := r.toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro k
  exact algebraicHenselizationHomEquiv (Ideal.Quotient.mk I) p hp
    r hC (quotientTensorMap I p r k)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in

private theorem henselizationHomEquiv_symm_apply_tmul
    (r : A →+* C) (hC : r.IsIndEtale) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    letI := r.toAlgebra
    letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    ∀ (hH : C →ₐ[A] algebraicHenselization (p.comp (Ideal.Quotient.mk I))) (c : C),
      (algebraicHenselizationHomEquiv (Ideal.Quotient.mk I) p hp r hC).symm hH
          (1 ⊗ₜ[A] c) =
        (algebraicHenselizationToTarget
          (p.comp (Ideal.Quotient.mk I))).hom (hH c) := by
  letI := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  letI := r.toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro hH c
  change
    (Algebra.TensorProduct.lift (Algebra.ofId (A ⧸ I) B)
      ((algebraicHenselizationToTarget
        (p.comp (Ideal.Quotient.mk I))).hom.comp hH)
      (fun _ _ ↦ Commute.all _ _)) (1 ⊗ₜ[A] c) = _
  simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in

private theorem liftToHenselization_toTarget
    (r : A →+* C) (hC : r.IsIndEtale) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    letI := r.toAlgebra
    ∀ (k : C →ₐ[A] B) (c : C),
    (algebraicHenselizationToTarget (p.comp (Ideal.Quotient.mk I))).hom
        (liftToHenselization I p hp r hC k c) = k c := by
  letI := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  letI := r.toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsScalarTower A (A ⧸ I) (A ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro k c
  let e := algebraicHenselizationHomEquiv (Ideal.Quotient.mk I) p hp
    r hC
  let φ := quotientTensorMap I p r k
  have h := congrArg
    (fun z : (A ⧸ I) ⊗[A] C →ₐ[A ⧸ I] B ↦ z (1 ⊗ₜ[A] c))
    (e.symm_apply_apply φ)
  calc
    _ = e.symm (e φ) (1 ⊗ₜ[A] c) :=
      (henselizationHomEquiv_symm_apply_tmul I p hp r hC (e φ) c).symm
    _ = φ (1 ⊗ₜ[A] c) := h
    _ = k c := by simp [φ, quotientTensorMap]

private theorem liftToHenselization_unique
    (r : A →+* C) (hC : r.IsIndEtale) (hp : p.IsIndEtale) :
    letI := (Ideal.Quotient.mk I).toAlgebra
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    letI := r.toAlgebra
    ∀ (h₁ h₂ :
      letI := p.toAlgebra
      letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
      letI := r.toAlgebra
      C →ₐ[A] algebraicHenselization (p.comp (Ideal.Quotient.mk I)))
    (_heq :
      letI := p.toAlgebra
      letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
      letI := r.toAlgebra
      (algebraicHenselizationToTarget
          (p.comp (Ideal.Quotient.mk I))).hom.toRingHom.comp
          h₁.toRingHom =
        (algebraicHenselizationToTarget
          (p.comp (Ideal.Quotient.mk I))).hom.toRingHom.comp
          h₂.toRingHom), h₁ = h₂ := by
  letI := (Ideal.Quotient.mk I).toAlgebra
  letI := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  letI := r.toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro h₁ h₂ heq
  let e := algebraicHenselizationHomEquiv (Ideal.Quotient.mk I) p hp
    r hC
  apply e.symm.injective
  apply DFunLike.ext _ _
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul q c =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      rw [map_smul, map_smul]
      rw [henselizationHomEquiv_symm_apply_tmul I p hp r hC,
        henselizationHomEquiv_symm_apply_tmul I p hp r hC]
      exact congrArg (fun b ↦ q • b) (DFunLike.congr_fun heq c)

end D0Adjunction

private theorem algebraicHenselizationCounit_surjective
    (I : Ideal A) {B : Type u} [CommRing B]
    (p : A ⧸ I →+* B) (hp : p.IsIndEtale) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    Function.Surjective
      (algebraicHenselizationToTarget
        (p.comp (Ideal.Quotient.mk I))).hom := by
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  letI : Algebra A (A ⧸ I) := q.toAlgebra
  letI : Algebra (A ⧸ I) B := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let P : IndEtalePresentation p := Classical.choice hp
  intro b
  obtain ⟨j, x, hx⟩ :=
    Types.jointly_surjective_of_isColimit
      (presentationTargetUnderlyingIsColimit P) b
  let E₀ : Type u := P.diagram.obj j
  letI : CommRing E₀ := inferInstance
  letI : Algebra (A ⧸ I) E₀ := (P.diagram.obj j).algebra
  let stage : E₀ →ₐ[A ⧸ I] B := (presentationTargetCocone P).ι.app j |>.hom
  have hE₀ : (algebraMap (A ⧸ I) E₀).Etale :=
    RingHom.etale_algebraMap.mpr (P.etale j)
  obtain ⟨C, instC, algC, g, hCetale, hg, hcompat, _hker⟩ :=
    exists_etalePresentationLift I (algebraMap (A ⧸ I) E₀) hE₀
  letI : CommRing C := instC
  letI : Algebra A C := algC
  let r : A →+* C := algebraMap A C
  have hr : r.IsIndEtale :=
    (RingHom.etale_algebraMap.mpr hCetale).isIndEtale
  letI : Algebra A C := r.toAlgebra
  let k : C →ₐ[A] B :=
    { toRingHom := stage.toRingHom.comp g
      commutes' := fun a ↦ by
        have ha := DFunLike.congr_fun hcompat a
        have ha' : g (r a) =
            algebraMap (A ⧸ I) E₀ (Ideal.Quotient.mk I a) := by
          exact ha
        change stage (g (r a)) = p (Ideal.Quotient.mk I a)
        rw [ha']
        exact stage.commutes (Ideal.Quotient.mk I a) }
  let hH : C →ₐ[A] algebraicHenselization (p.comp q) :=
    liftToHenselization I p hp r hr k
  obtain ⟨c, hc⟩ := hg x
  refine ⟨hH c, ?_⟩
  rw [liftToHenselization_toTarget I p hp r hr k c]
  change stage (g c) = b
  rw [hc]
  exact hx

private noncomputable def quotientAlgHom
    (I : Ideal A) {C B : Type u} [CommRing C] [CommRing B]
    [Algebra A C] (p : A ⧸ I →+* B) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    ∀ (_k : C →ₐ[A] B),
      C ⧸ I.map (algebraMap A C) →ₐ[A ⧸ I] B := by
  letI := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  intro k
  have hkill : I.map (algebraMap A C) ≤ RingHom.ker k.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change k (algebraMap A C a) = 0
    rw [k.commutes]
    change p (Ideal.Quotient.mk I a) = 0
    rw [show Ideal.Quotient.mk I a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      map_zero]
  let kRing : C ⧸ I.map (algebraMap A C) →+* B :=
    Ideal.Quotient.lift (I.map (algebraMap A C)) k.toRingHom hkill
  refine { toRingHom := kRing, commutes' := ?_ }
  intro abar
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  change kRing (Ideal.Quotient.mk (I.map (algebraMap A C)) (algebraMap A C a)) =
    p (Ideal.Quotient.mk I a)
  rw [show kRing
      (Ideal.Quotient.mk (I.map (algebraMap A C)) (algebraMap A C a)) =
      k (algebraMap A C a) from
    Ideal.Quotient.lift_mk _ _ _]
  exact k.commutes a

private theorem quotient_etale
    (I : Ideal A) {C : Type u} [CommRing C]
    [Algebra A C] (hC : Algebra.Etale A C) :
    Algebra.Etale (A ⧸ I) (C ⧸ I.map (algebraMap A C)) := by
  letI : Algebra.Etale (A ⧸ I) ((A ⧸ I) ⊗[A] C) :=
    Algebra.Etale.baseChange A C (A ⧸ I)
  exact Algebra.Etale.of_equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).symm

private theorem exists_stageFactor_killing
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (p : R →+* T) (P : IndEtalePresentation p)
    [Algebra R S] (hS : Algebra.Etale R S) :
    letI := p.toAlgebra
    ∀ (k : S →ₐ[R] T) (x : S), k x = 0 →
    ∃ (j : P.Index) (d : S →ₐ[R] P.diagram.obj j),
      ((presentationTargetCocone P).ι.app j).hom.comp d = k ∧
        d x = 0 := by
  letI := p.toAlgebra
  intro k x hx
  let E := commAlgCatEquivUnder (CommRingCat.of R)
  let U : CommAlgCat.{u} R ⥤ CommRingCat.{u} :=
    forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  let H : CommAlgCat.{u} R ⥤ CommRingCat.{u} :=
    E.functor ⋙ Under.forget (CommRingCat.of R)
  let F : P.Index ⥤ CommRingCat.{u} := P.diagram ⋙ U
  let c : Cocone F := U.mapCocone (presentationTargetCocone P)
  letI : PreservesColimit P.diagram H := inferInstance
  letI : PreservesColimit P.diagram U :=
    preservesColimit_of_natIso P.diagram (commAlgRingForgetIso R)
  let hc : IsColimit c :=
    isColimitOfPreserves U (presentationTargetIsColimit P)
  let sourceMap : CommRingCat.of R ⟶ CommRingCat.of S :=
    CommRingCat.ofHom (algebraMap R S)
  let α : (Functor.const P.Index).obj (CommRingCat.of R) ⟶ F :=
    { app := fun j ↦ CommRingCat.ofHom (algebraMap R (P.diagram.obj j))
      naturality := fun i j q ↦ by
        ext r
        exact ((P.diagram.map q).hom.commutes r).symm }
  have hfp : sourceMap.hom.FinitePresentation :=
    (RingHom.etale_algebraMap.mpr hS).finitePresentation
  have hbase : ∀ j, sourceMap ≫ U.map (CommAlgCat.ofHom k) =
      α.app j ≫ c.ι.app j := by
    intro j
    ext r
    exact k.commutes r |>.trans (((presentationTargetCocone P).ι.app j).hom.commutes r).symm
  obtain ⟨j, dRing, hdBase, hdFactor⟩ :=
    RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      (R := CommRingCat.of R) (F := F) (α := α) (f := sourceMap) (c := c)
      hc hfp (U.map (CommAlgCat.ofHom k)) hbase
  let d : S →ₐ[R] P.diagram.obj j :=
    { toRingHom := dRing.hom
      commutes' := fun r ↦ by
        have hr := congrArg
          (fun z : CommRingCat.of R ⟶ F.obj j ↦ z.hom r) hdBase
        exact hr }
  have hdFactorAlg : ((presentationTargetCocone P).ι.app j).hom.comp d = k := by
    apply AlgHom.ext
    intro s
    have hs := congrArg (fun z : CommRingCat.of S ⟶ CommRingCat.of T ↦ z.hom s)
      hdFactor
    exact hs.symm
  have hzeroAtTarget : c.ι.app j (d x) = c.ι.app j 0 := by
    rw [map_zero]
    exact (congrArg (fun z : S →ₐ[R] T ↦ z x) hdFactorAlg).trans hx
  obtain ⟨j', u, v, huv⟩ :=
    Concrete.isColimit_exists_of_rep_eq F hc (d x) (0 : P.diagram.obj j) hzeroAtTarget
  let d' : S →ₐ[R] P.diagram.obj j' := (P.diagram.map u).hom.comp d
  refine ⟨j', d', ?_, ?_⟩
  · apply AlgHom.ext
    intro s
    change ((presentationTargetCocone P).ι.app j').hom ((P.diagram.map u).hom (d s)) = k s
    have hw := (presentationTargetCocone P).w u
    have hws := congrArg (fun z : P.diagram.obj j ⟶ CommAlgCat.of R T ↦ z.hom (d s)) hw
    exact hws.trans (congrArg (fun z : S →ₐ[R] T ↦ z s) hdFactorAlg)
  · change (P.diagram.map u).hom (d x) = 0
    have huv' : (P.diagram.map u).hom (d x) = (P.diagram.map v).hom 0 := huv
    simpa using huv'

private theorem algebraicHenselizationCounit_ker_le
    (I : Ideal A) {B : Type u} [CommRing B]
    (p : A ⧸ I →+* B) (hp : p.IsIndEtale) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    RingHom.ker
        (algebraicHenselizationToTarget
          (p.comp (Ideal.Quotient.mk I))).hom.toRingHom ≤
      I.map (algebraMap A
        (algebraicHenselization (p.comp (Ideal.Quotient.mk I))) :
          A →+* algebraicHenselization (p.comp (Ideal.Quotient.mk I))) := by
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  letI : Algebra A (A ⧸ I) := q.toAlgebra
  letI : Algebra (A ⧸ I) B := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  letI : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e : algebraicHenselization (p.comp q) →ₐ[A] B :=
    (algebraicHenselizationToTarget (p.comp q)).hom
  let rH : A →+* algebraicHenselization (p.comp q) :=
    algebraMap A (algebraicHenselization (p.comp q))
  let PH : IndEtalePresentation
      (algebraMap A (algebraicHenselization
        (p.comp (Ideal.Quotient.mk I)))) :=
    Classical.choice
      (algebraicHenselization_isIndEtale
        (p.comp (Ideal.Quotient.mk I)))
  intro z hz
  obtain ⟨j, c₀, hc₀⟩ :=
    Types.jointly_surjective_of_isColimit
      (presentationTargetUnderlyingIsColimit PH) z
  let C : Type u := PH.diagram.obj j
  letI : CommRing C := inferInstance
  let c : C := c₀
  let algC : Algebra A C := inferInstance
  let rC : A →+* C := algebraMap A C
  let legRaw : @AlgHom A C (algebraicHenselization (p.comp q)) _ _ _ algC
      rH.toAlgebra :=
    (presentationTargetCocone PH).ι.app j |>.hom
  have hrC_etale : rC.Etale := by
    change (algebraMap A (PH.diagram.obj j)).Etale
    exact RingHom.etale_algebraMap.mpr (PH.etale j)
  have hAlgH : (inferInstance : Algebra A
      (algebraicHenselization (p.comp q))).algebraMap = rH.toAlgebra.algebraMap := rfl
  let leg : C →ₐ[A] algebraicHenselization (p.comp q) :=
    algHomChangeTargetAlgebra algC rH.toAlgebra
      (inferInstance : Algebra A (algebraicHenselization (p.comp q))) hAlgH legRaw
  have hc : leg c = z := by exact hc₀
  have hCetale : Algebra.Etale A C := PH.etale j
  have hrC : rC.IsIndEtale := hrC_etale.isIndEtale
  let k : C →ₐ[A] B := e.comp leg
  let Cbar : Type u := C ⧸ I.map (algebraMap A C)
  let kbar : Cbar →ₐ[A ⧸ I] B := quotientAlgHom I p k
  let cbar : Cbar := Ideal.Quotient.mk (I.map (algebraMap A C)) c
  have hkbar : kbar cbar = 0 := by
    change k c = 0
    change e (leg c) = 0
    rw [hc]
    exact hz
  let PT : IndEtalePresentation p := Classical.choice hp
  letI : Algebra.Etale (A ⧸ I) Cbar := quotient_etale I hCetale
  obtain ⟨jT, dbar, hdbarFactor, hdbarZero⟩ :=
    exists_stageFactor_killing p PT (quotient_etale I hCetale) kbar cbar hkbar
  let T : Type u := PT.diagram.obj jT
  letI : CommRing T := inferInstance
  letI : Algebra (A ⧸ I) T := (PT.diagram.obj jT).algebra
  let stageT : T →ₐ[A ⧸ I] B := (presentationTargetCocone PT).ι.app jT |>.hom
  have hdbarEtale : dbar.toRingHom.Etale := by
    apply etale_right_of_comp (algebraMap (A ⧸ I) Cbar) dbar.toRingHom
    · exact RingHom.etale_algebraMap.mpr (quotient_etale I hCetale)
    · have hT : (algebraMap (A ⧸ I) T).Etale :=
        RingHom.etale_algebraMap.mpr (PT.etale jT)
      have hcomp : dbar.toRingHom.comp (algebraMap (A ⧸ I) Cbar) =
          algebraMap (A ⧸ I) T := by
        ext a
        exact dbar.commutes a
      rw [hcomp]
      exact hT
  let IC : Ideal C := I.map rC
  obtain ⟨D, instD, algD, gD, hDetale, _hgD, hcompatD, hkerD⟩ :=
    exists_etalePresentationLift IC dbar.toRingHom hdbarEtale
  letI : CommRing D := instD
  letI : Algebra C D := algD
  let s : C →+* D := algebraMap C D
  let rD : A →+* D := s.comp rC
  have hrD_etale : rD.Etale :=
    RingHom.Etale.stableUnderComposition rC s
      (RingHom.etale_algebraMap.mpr hCetale)
      (RingHom.etale_algebraMap.mpr hDetale)
  have hrD : rD.IsIndEtale := hrD_etale.isIndEtale
  letI : Algebra A D := rD.toAlgebra
  let sA : C →ₐ[A] D :=
    { toRingHom := s
      commutes' := fun a ↦ rfl }
  have htargetCompat (x : C) : stageT (gD (s x)) = k x := by
    have hx := DFunLike.congr_fun hcompatD x
    have hx' : gD (s x) = dbar (Ideal.Quotient.mk IC x) := by
      exact hx
    have hfac := congrArg (fun h : Cbar →ₐ[A ⧸ I] B ↦
      h (Ideal.Quotient.mk IC x)) hdbarFactor
    change stageT (gD (s x)) = k x
    rw [hx']
    exact hfac
  let kD : D →ₐ[A] B :=
    { toRingHom := stageT.toRingHom.comp gD
      commutes' := fun a ↦ by
        exact (htargetCompat (rC a)).trans (k.commutes a) }
  let hD : D →ₐ[A] algebraicHenselization (p.comp q) :=
    liftToHenselization I p hp rD hrD kD
  let hDsA : C →ₐ[A] algebraicHenselization (p.comp q) := hD.comp sA
  have hcounitComp : e.toRingHom.comp leg.toRingHom =
      e.toRingHom.comp hDsA.toRingHom := by
    ext x
    change k x = e (hD (s x))
    rw [liftToHenselization_toTarget I p hp rD hrD kD (s x)]
    exact (htargetCompat x).symm
  let algRC : Algebra A C := rC.toAlgebra
  have hAlgC : algRC.algebraMap = algC.algebraMap := rfl
  let leg' : @AlgHom A C (algebraicHenselization (p.comp q)) _ _ _ algRC
      (inferInstance : Algebra A (algebraicHenselization (p.comp q))) :=
    algHomChangeSourceAlgebra algC algRC
      (inferInstance : Algebra A (algebraicHenselization (p.comp q))) hAlgC leg
  let hDsA' : @AlgHom A C (algebraicHenselization (p.comp q)) _ _ _ algRC
      (inferInstance : Algebra A (algebraicHenselization (p.comp q))) :=
    algHomChangeSourceAlgebra algC algRC
      (inferInstance : Algebra A (algebraicHenselization (p.comp q))) hAlgC hDsA
  have hcounitComp' : e.toRingHom.comp leg'.toRingHom =
      e.toRingHom.comp hDsA'.toRingHom := by
    ext x
    exact DFunLike.congr_fun hcounitComp x
  have hleg' : leg' = hDsA' :=
    liftToHenselization_unique I p rC hrC hp leg' hDsA' hcounitComp'
  have hleg : leg = hDsA := by
    apply DFunLike.ext _ _
    intro x
    exact congrArg (fun h ↦ h x) hleg'
  have hsKernel : s c ∈ IC.map s := by
    rw [← hkerD, RingHom.mem_ker]
    have hcD := DFunLike.congr_fun hcompatD c
    have hcD' : gD (s c) = dbar (Ideal.Quotient.mk IC c) := by
      exact hcD
    change gD (s c) = 0
    rw [hcD']
    exact hdbarZero
  have hsI : s c ∈ I.map rD := by
    rw [show I.map rD = IC.map s by
      simp only [IC, rD, Ideal.map_map]]
    exact hsKernel
  have hhDI : hD (s c) ∈ I.map
      (algebraMap A (algebraicHenselization (p.comp q))) := by
    have hm := Ideal.mem_map_of_mem hD.toRingHom hsI
    rw [Ideal.map_map] at hm
    have hcomp : hD.toRingHom.comp rD =
        algebraMap A (algebraicHenselization (p.comp q)) := by
      ext a
      exact hD.commutes a
    rw [hcomp] at hm
    exact hm
  change z ∈ I.map
    (algebraMap A (algebraicHenselization (p.comp q)))
  rw [← hc, hleg]
  exact hhDI

private theorem algebraicHenselizationCounit_map_le_ker
    (I : Ideal A) {B : Type u} [CommRing B]
    (p : A ⧸ I →+* B) (_hp : p.IsIndEtale) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    I.map (algebraMap A
        (algebraicHenselization (p.comp (Ideal.Quotient.mk I))) :
          A →+* algebraicHenselization (p.comp (Ideal.Quotient.mk I))) ≤
      RingHom.ker
        (algebraicHenselizationToTarget
          (p.comp (Ideal.Quotient.mk I))).hom.toRingHom := by
  letI : Algebra (A ⧸ I) B := p.toAlgebra
  letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker]
  calc
    _ = algebraMap A B a :=
      (algebraicHenselizationToTarget
        (p.comp (Ideal.Quotient.mk I))).hom.commutes a
    _ = p (Ideal.Quotient.mk I a) := rfl
    _ = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

private theorem algebraicHenselizationCounit_ker
    (I : Ideal A) {B : Type u} [CommRing B]
    (p : A ⧸ I →+* B) (hp : p.IsIndEtale) :
    letI := p.toAlgebra
    letI : Algebra A B := (p.comp (Ideal.Quotient.mk I)).toAlgebra
    RingHom.ker
        (algebraicHenselizationToTarget
          (p.comp (Ideal.Quotient.mk I))).hom.toRingHom =
      I.map (algebraMap A
        (algebraicHenselization (p.comp (Ideal.Quotient.mk I))) :
          A →+* algebraicHenselization (p.comp (Ideal.Quotient.mk I))) := by
  apply le_antisymm
  · exact algebraicHenselizationCounit_ker_le I p hp
  · exact algebraicHenselizationCounit_map_le_ker I p hp

end QuotientImplementation

end WeilConjectures.Etale


