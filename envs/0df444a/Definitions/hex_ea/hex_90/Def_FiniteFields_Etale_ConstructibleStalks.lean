-- Prove2me | Definitions.hex_ea.hex_90.Def_FiniteFields_Etale_ConstructibleStalks
-- name    : FiniteFields_Etale_ConstructibleStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:18.798312+00:00
-- url     : https://prove2.me/theorems/ea9046bd-7b94-57ed-b017-4c3811d4a2f7
-- title:
--   Geometric stalks of constructible étale sheaves are finite torsion groups
-- statement:
--   For a scheme $S$ and a point $x\in S$, `geometricStalk x` is the stalk functor of abelian sheaves on the small étale site of $S$ at the geometric point $\operatorname{Spec}\overline{\kappa(x)}^{\mathrm{sep}}\to S$ (separable closure of the residue field).
--   - The stalk of the constant sheaf with value $A$ is $A$ (`geometricStalk_constantIso`).
--   - The stalks of a finite locally constant sheaf are finite.
--   - The stalks of a constructible torsion sheaf (finite locally constant on the strata of a finite constructible stratification) are finite and torsion (`constructibleTorsion_geometricStalk_finite`, `constructibleTorsion_geometricStalk_torsion`).
-- source:
--   SGA 4½, Rapport, §1–2 (stalks at geometric points, constructible sheaves); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_f8.hex_8f.Def_FiniteFields_Etale_Points
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric stalks of constructible étale sheaves are finite torsion groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory.MorphismProperty

universe u

private noncomputable def canonicalGeometricPointMap {S : Scheme.{u}} (x : S) :
    AlgebraicGeometry.Spec (.of (SeparableClosure (S.residueField x))) ⟶ S :=
  (Scheme.SpecToEquivOfField (SeparableClosure (S.residueField x)) S).2
    ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x)
      (SeparableClosure (S.residueField x)))⟩

def geometricStalk {S : Scheme.{u}} (x : S) : SmallEtaleAbelianSheaf S ⥤ Ab.{u + 1} :=
  (geometricPointSmallEtale (canonicalGeometricPointMap x)).sheafFiber

private def constantPresheafObjIso
    {C : Type (u + 1)} [Category.{u} C] (A : Ab.{u + 1}) (X : Cᵒᵖ) :
    ((Functor.const Cᵒᵖ).obj A).obj X ≅ A :=
  Iso.refl A

private noncomputable def pointConstantPresheafFiberIso
    {C : Type (u + 1)} [Category.{u} C] [HasTerminal C]
    {J : GrothendieckTopology C}
    (Φ : CategoryTheory.GrothendieckTopology.Point.{u, u, u + 1} J)
    (A : Ab.{u + 1}) :
    Φ.presheafFiber.obj ((Functor.const Cᵒᵖ).obj A) ≅ A := by
  let T : C := ⊤_ C
  letI : Unique (Φ.fiber.obj T) := Φ.uniqueFiberObj T terminalIsTerminal
  let t : Φ.fiber.obj T := default
  let hcompat : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : Φ.fiber.obj X),
      ((Functor.const Cᵒᵖ).obj A).map f.op ≫
          (constantPresheafObjIso A (op X)).hom =
        (constantPresheafObjIso A (op Y)).hom := by
    intros
    rfl
  let hom : Φ.presheafFiber.obj ((Functor.const Cᵒᵖ).obj A) ⟶ A :=
    Φ.presheafFiberDesc (fun X _ ↦ (constantPresheafObjIso A (op X)).hom) hcompat
  let inv : A ⟶ Φ.presheafFiber.obj ((Functor.const Cᵒᵖ).obj A) :=
    (constantPresheafObjIso A (op T)).inv ≫
      Φ.toPresheafFiber T t ((Functor.const Cᵒᵖ).obj A)
  have hdesc (X : C) (x : Φ.fiber.obj X) :
      Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj A) ≫ hom =
        (constantPresheafObjIso A (op X)).hom := by
    simp [hom, Φ.toPresheafFiber_presheafFiberDesc
      (P := (Functor.const Cᵒᵖ).obj A) (T := A)
      (φ := fun X _ ↦ (constantPresheafObjIso A (op X)).hom)
      (hφ := hcompat) X x]
  exact
    { hom := hom
      inv := inv
      hom_inv_id := by
        refine Φ.presheafFiber_hom_ext (fun X x ↦ ?_)
        change (Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj A) ≫ hom) ≫ inv =
          Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj A)
        rw [hdesc]
        let f : X ⟶ T := terminal.from X
        have h := Φ.toPresheafFiber_w f x ((Functor.const Cᵒᵖ).obj A)
        rw [Subsingleton.elim (Φ.fiber.map f x) t] at h
        dsimp only [inv]
        rw [← h]
        rfl
      inv_hom_id := by
        have h := hdesc T t
        dsimp only [inv]
        rw [Category.assoc, h]
        exact (constantPresheafObjIso A (op T)).inv_hom_id }

private noncomputable def pointConstantSheafFiberIso
    {C : Type (u + 1)} [Category.{u} C] [HasTerminal C]
    {J : GrothendieckTopology C}
    (Φ : CategoryTheory.GrothendieckTopology.Point.{u, u, u + 1} J)
    (A : Ab.{u + 1}) :
    Φ.sheafFiber.obj ((constantSheaf J Ab.{u + 1}).obj A) ≅ A :=
  (Φ.presheafToSheafCompSheafFiberIso Ab.{u + 1}).app
      ((Functor.const Cᵒᵖ).obj A) ≪≫
    pointConstantPresheafFiberIso Φ A

def geometricStalk_constantIso {S : Scheme.{u}} (x : S) (A : Ab.{u + 1}) :
    (geometricStalk x).obj
        ((constantSheaf (smallEtaleSiteTopology S) Ab.{u + 1}).obj A) ≅ A :=
  pointConstantSheafFiberIso _ A

set_option backward.isDefEq.respectTransparency false in
private def geometricPointFactorFiberEquiv
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (l : AlgebraicGeometry.Spec (.of Ω) ⟶ X) (f : X ⟶ Y)
    (U : SmallEtaleSite Y) :
    (geometricPointSmallEtale (l ≫ f)).fiber.obj U ≃
      ((smallEtaleBaseChange f ⋙ (geometricPointSmallEtale l).fiber).obj U) where
  toFun a := Over.homMk (pullback.lift a.left l a.w) (by
    change pullback.lift a.left l a.w ≫ pullback.snd U.hom f = l
    exact pullback.lift_snd _ _ _)
  invFun b := Over.homMk (b.left ≫ pullback.fst U.hom f) (by
    change (b.left ≫ pullback.fst U.hom f) ≫ U.hom = l ≫ f
    have hc : pullback.fst U.hom f ≫ U.hom = pullback.snd U.hom f ≫ f :=
      pullback.condition
    have hb : b.left ≫ pullback.snd U.hom f = l := b.w
    have hbf : (b.left ≫ pullback.snd U.hom f) ≫ f = l ≫ f := by
      rw [hb]
    calc
      _ = b.left ≫ (pullback.fst U.hom f ≫ U.hom) := Category.assoc _ _ _
      _ = b.left ≫ (pullback.snd U.hom f ≫ f) :=
        congrArg (fun k : pullback U.hom f ⟶ Y ↦ b.left ≫ k) hc
      _ = (b.left ≫ pullback.snd U.hom f) ≫ f := (Category.assoc _ _ _).symm
      _ = l ≫ f := hbf)
  left_inv a := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  right_inv b := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans b.w.symm

set_option backward.isDefEq.respectTransparency false in
private def geometricPointFactorFiberIso
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (l : AlgebraicGeometry.Spec (.of Ω) ⟶ X) (f : X ⟶ Y) :
    (geometricPointSmallEtale (l ≫ f)).fiber ≅
      smallEtaleBaseChange f ⋙ (geometricPointSmallEtale l).fiber :=
  NatIso.ofComponents
    (fun U ↦ (geometricPointFactorFiberEquiv l f U).toIso)
    (by
      intro U V g
      ext a
      apply Over.OverMorphism.ext
      have hg : g.left ≫ V.hom = U.hom := by
        simpa only [Functor.id_obj, Functor.id_map] using Over.w g
      have ha : a.left ≫ U.hom = l ≫ f := a.w
      have hc : pullback.fst U.hom f ≫ U.hom = pullback.snd U.hom f ≫ f :=
        pullback.condition
      let ql : (a.left ≫ g.left) ≫ V.hom = l ≫ f := by
        calc
          _ = a.left ≫ (g.left ≫ V.hom) := Category.assoc _ _ _
          _ = a.left ≫ U.hom := congrArg
            (fun k : U.left ⟶ Y ↦ a.left ≫ k) hg
          _ = l ≫ f := ha
      let qm : (pullback.fst U.hom f ≫ g.left) ≫ V.hom =
          pullback.snd U.hom f ≫ f := by
        calc
          _ = pullback.fst U.hom f ≫ (g.left ≫ V.hom) := Category.assoc _ _ _
          _ = pullback.fst U.hom f ≫ U.hom := congrArg
            (fun k : U.left ⟶ Y ↦ pullback.fst U.hom f ≫ k) hg
          _ = pullback.snd U.hom f ≫ f := hc
      dsimp [geometricPointFactorFiberEquiv, geometricPointSmallEtale,
        smallEtaleBaseChange, CategoryTheory.MorphismProperty.Over.pullback]
      apply pullback.hom_ext
      · change pullback.lift (a.left ≫ g.left) l ql ≫ pullback.fst V.hom f =
          (pullback.lift a.left l a.w ≫
            pullback.lift (pullback.fst U.hom f ≫ g.left)
              (pullback.snd U.hom f) qm) ≫ pullback.fst V.hom f
        calc
          _ = a.left ≫ g.left := pullback.lift_fst _ _ _
          _ = (pullback.lift a.left l a.w ≫ pullback.fst U.hom f) ≫ g.left :=
            congrArg
              (fun k : AlgebraicGeometry.Spec (.of Ω) ⟶ U.left ↦ k ≫ g.left)
              (pullback.lift_fst a.left l a.w).symm
          _ = pullback.lift a.left l a.w ≫
              (pullback.fst U.hom f ≫ g.left) := Category.assoc _ _ _
          _ = pullback.lift a.left l a.w ≫
              (pullback.lift (pullback.fst U.hom f ≫ g.left)
                (pullback.snd U.hom f) qm ≫ pullback.fst V.hom f) :=
            congrArg (fun k : pullback U.hom f ⟶ V.left ↦
              pullback.lift a.left l a.w ≫ k)
              (pullback.lift_fst _ _ _).symm
          _ = _ := (Category.assoc _ _ _).symm
      · change pullback.lift (a.left ≫ g.left) l ql ≫ pullback.snd V.hom f =
          (pullback.lift a.left l a.w ≫
            pullback.lift (pullback.fst U.hom f ≫ g.left)
              (pullback.snd U.hom f) qm) ≫ pullback.snd V.hom f
        calc
          _ = l := pullback.lift_snd _ _ _
          _ = pullback.lift a.left l a.w ≫ pullback.snd U.hom f :=
            (pullback.lift_snd _ _ _).symm
          _ = pullback.lift a.left l a.w ≫
              (pullback.lift (pullback.fst U.hom f ≫ g.left)
                (pullback.snd U.hom f) qm ≫ pullback.snd V.hom f) :=
            congrArg (fun k : pullback U.hom f ⟶ X ↦
              pullback.lift a.left l a.w ≫ k)
              (pullback.lift_snd _ _ _).symm
          _ = _ := (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def pointPresheafFiberIsoOfFiberIso
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (Φ Ψ : CategoryTheory.GrothendieckTopology.Point.{u, u, u + 1} J)
    (e : Φ.fiber ≅ Ψ.fiber) :
    Φ.presheafFiber (A := Ab.{u + 1}) ≅ Ψ.presheafFiber (A := Ab.{u + 1}) := by
  let forward_compat (P : Cᵒᵖ ⥤ Ab.{u + 1}) :
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : Φ.fiber.obj X),
        P.map f.op ≫ Ψ.toPresheafFiber X (e.hom.app X x) P =
          Ψ.toPresheafFiber Y (e.hom.app Y (Φ.fiber.map f x)) P := by
    intro X Y f x
    rw [Ψ.toPresheafFiber_w]
    congr 1
    exact (e.hom.naturality_apply f x).symm
  let backward_compat (P : Cᵒᵖ ⥤ Ab.{u + 1}) :
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : Ψ.fiber.obj X),
        P.map f.op ≫ Φ.toPresheafFiber X (e.inv.app X x) P =
          Φ.toPresheafFiber Y (e.inv.app Y (Ψ.fiber.map f x)) P := by
    intro X Y f x
    rw [Φ.toPresheafFiber_w]
    congr 1
    exact (e.inv.naturality_apply f x).symm
  let forward (P : Cᵒᵖ ⥤ Ab.{u + 1}) :
      Φ.presheafFiber.obj P ⟶ Ψ.presheafFiber.obj P :=
    Φ.presheafFiberDesc
      (fun X x ↦ Ψ.toPresheafFiber X (e.hom.app X x) P)
      (forward_compat P)
  let backward (P : Cᵒᵖ ⥤ Ab.{u + 1}) :
      Ψ.presheafFiber.obj P ⟶ Φ.presheafFiber.obj P :=
    Ψ.presheafFiberDesc
      (fun X x ↦ Φ.toPresheafFiber X (e.inv.app X x) P)
      (backward_compat P)
  have hforward (P : Cᵒᵖ ⥤ Ab.{u + 1}) (X : C) (x : Φ.fiber.obj X) :
      Φ.toPresheafFiber X x P ≫ forward P =
        Ψ.toPresheafFiber X (e.hom.app X x) P := by
    simp [forward, Φ.toPresheafFiber_presheafFiberDesc
        (P := P) (T := Ψ.presheafFiber.obj P)
        (φ := fun X x ↦ Ψ.toPresheafFiber X (e.hom.app X x) P)
        (hφ := forward_compat P) X x]
  have hbackward (P : Cᵒᵖ ⥤ Ab.{u + 1}) (X : C) (x : Ψ.fiber.obj X) :
      Ψ.toPresheafFiber X x P ≫ backward P =
        Φ.toPresheafFiber X (e.inv.app X x) P := by
    simp [backward, Ψ.toPresheafFiber_presheafFiberDesc
        (P := P) (T := Φ.presheafFiber.obj P)
        (φ := fun X x ↦ Φ.toPresheafFiber X (e.inv.app X x) P)
        (hφ := backward_compat P) X x]
  refine NatIso.ofComponents (fun P ↦ ?_) ?_
  · exact
      { hom := forward P
        inv := backward P
        hom_inv_id := by
          apply Φ.presheafFiber_hom_ext
          intro X x
          change (Φ.toPresheafFiber X x P ≫ forward P) ≫ backward P =
            Φ.toPresheafFiber X x P
          rw [hforward, hbackward]
          simp
        inv_hom_id := by
          apply Ψ.presheafFiber_hom_ext
          intro X x
          change (Ψ.toPresheafFiber X x P ≫ backward P) ≫ forward P =
            Ψ.toPresheafFiber X x P
          rw [hbackward, hforward]
          simp }
  · intro P Q α
    apply Φ.presheafFiber_hom_ext
    intro X x
    change Φ.toPresheafFiber X x P ≫
        (Φ.presheafFiber.map α ≫ forward Q) =
      Φ.toPresheafFiber X x P ≫
        (forward P ≫ Ψ.presheafFiber.map α)
    rw [← Category.assoc, Φ.toPresheafFiber_naturality, Category.assoc, hforward,
      ← Category.assoc, hforward]
    exact (Ψ.toPresheafFiber_naturality α X (e.hom.app X x)).symm

private noncomputable def pointSheafFiberIsoOfFiberIso
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (Φ Ψ : CategoryTheory.GrothendieckTopology.Point.{u, u, u + 1} J)
    (e : Φ.fiber ≅ Ψ.fiber) :
    Φ.sheafFiber (A := Ab.{u + 1}) ≅ Ψ.sheafFiber (A := Ab.{u + 1}) :=
  Functor.isoWhiskerLeft (sheafToPresheaf J Ab.{u + 1})
    (pointPresheafFiberIsoOfFiberIso Φ Ψ e)

private def smallEtaleBaseChangeCoverPreserving {X Y : Scheme.{u}} (f : X ⟶ Y) :
    CoverPreserving (smallEtaleSiteTopology Y) (smallEtaleSiteTopology X)
      (smallEtaleBaseChange f) :=
  CoverPreserving.of_isContinuous _ _ _

private def elementsEquivalenceOfNatIso
    {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u} (e : F ≅ G) :
    F.Elements ≌ G.Elements :=
  Cat.equivOfIso (Functor.elementsFunctor.mapIso e)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def geometricPointPullbackSheafFiberIso
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (l : AlgebraicGeometry.Spec (.of Ω) ⟶ X) (f : X ⟶ Y) :
    (geometricPointSmallEtale (l ≫ f)).sheafFiber (A := Ab.{u + 1}) ≅
      smallEtalePullback f ⋙
        (geometricPointSmallEtale l).sheafFiber (A := Ab.{u + 1}) := by
  letI : HasFiniteLimits (SmallEtaleSite Y) := by
    change HasFiniteLimits
      (CategoryTheory.MorphismProperty.Over @AlgebraicGeometry.Etale ⊤ Y)
    exact hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI : RepresentablyFlat (smallEtaleBaseChange f) :=
    flat_of_preservesFiniteLimits _
  let hF := smallEtaleBaseChangeCoverPreserving f
  let E := elementsEquivalenceOfNatIso (geometricPointFactorFiberIso l f)
  letI : InitiallySmall
      (smallEtaleBaseChange f ⋙ (geometricPointSmallEtale l).fiber).Elements :=
    initiallySmall_of_initial_of_initiallySmall E.functor
  exact pointSheafFiberIsoOfFiberIso
      (geometricPointSmallEtale (l ≫ f))
      ((geometricPointSmallEtale l).comap (smallEtaleBaseChange f) hF)
      (geometricPointFactorFiberIso l f) ≪≫
    (geometricPointSmallEtale l).sheafFiberComapIso
      (smallEtaleBaseChange f) hF Ab.{u + 1}

private theorem finiteLocallyConstant_geometricPoint_finite
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : AlgebraicGeometry.Spec (.of Ω) ⟶ S) {F : SmallEtaleAbelianSheaf S}
    (hF : IsFiniteLocallyConstant F) :
    Finite ((geometricPointSmallEtale s).sheafFiber (A := Ab.{u + 1}) |>.obj F) := by
  obtain ⟨P⟩ := hF
  obtain ⟨j, y, hy⟩ := P.cover.exists_eq (s default)
  letI : P.cover.Over S := P.over
  letI : AlgebraicGeometry.Etale (P.cover.f j) := P.cover.map_prop j
  obtain ⟨l, hl, _⟩ := Backport.Scheme.existsFacOfEtaleOfIsSepClosed
    (P.cover.f j) s y hy
  let e : (geometricPointSmallEtale (l ≫ P.cover.f j)).sheafFiber.obj F ≅
      P.coefficient j :=
    (geometricPointPullbackSheafFiberIso l (P.cover.f j)).app F ≪≫
      (geometricPointSmallEtale l).sheafFiber.mapIso (P.pullbackIso j) ≪≫
      pointConstantSheafFiberIso (geometricPointSmallEtale l) (P.coefficient j)
  rw [hl] at e
  letI : Finite (P.coefficient j) := P.coefficient_finite j
  exact Finite.of_injective e.hom
    (ConcreteCategory.bijective_of_isIso e.hom).injective

theorem finiteLocallyConstant_geometricStalk_finite
    {S : Scheme.{u}} (x : S) {F : SmallEtaleAbelianSheaf S}
    (hF : IsFiniteLocallyConstant F) : Finite ((geometricStalk x).obj F) := by
  exact finiteLocallyConstant_geometricPoint_finite (canonicalGeometricPointMap x) hF

private theorem residueFieldMap_bijective_of_surjectiveOnStalks
    {X Y : Scheme.{u}} (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.residueFieldMap x) := by
  refine ⟨RingHom.injective _, ?_⟩
  intro b
  obtain ⟨a, rfl⟩ := X.residue_surjective x b
  obtain ⟨c, hc⟩ := f.stalkMap_surjective x a
  refine ⟨Y.residue (f x) c, ?_⟩
  change (Y.residue (f x) ≫ f.residueFieldMap x) c = X.residue x a
  rw [Scheme.residue_residueFieldMap]
  exact congrArg (X.residue x) hc

private theorem existsFacOfImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsImmersion f]
    {Ω : Type u} [Field Ω] (s : AlgebraicGeometry.Spec (.of Ω) ⟶ Y)
    (x : X) (hx : f x = s default) :
    ∃ l : AlgebraicGeometry.Spec (.of Ω) ⟶ X, l ≫ f = s ∧ l default = x := by
  obtain ⟨⟨y, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω Y).symm.surjective s
  obtain rfl : f x = y := by simpa [Scheme.SpecToEquivOfField] using hx
  letI : IsIso (f.residueFieldMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (residueFieldMap_bijective_of_surjectiveOnStalks f x)
  let b : X.residueField x ⟶ .of Ω := inv (f.residueFieldMap x) ≫ a
  refine ⟨AlgebraicGeometry.Spec.map b ≫ X.fromSpecResidueField x, ?_, ?_⟩
  · have hfac : f.residueFieldMap x ≫ b = a := by simp [b]
    simp [Scheme.SpecToEquivOfField, ← hfac]
  · exact X.fromSpecResidueField_apply x _

theorem constructibleTorsion_geometricStalk_finite
    {S : Scheme.{u}} (x : S) {F : SmallEtaleAbelianSheaf S}
    (hF : IsConstructibleTorsion F) : Finite ((geometricStalk x).obj F) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  let Ua : S.affineOpens := ⟨U, hU⟩
  obtain ⟨T, hT⟩ := hF Ua
  let s := canonicalGeometricPointMap x
  let sU : AlgebraicGeometry.Spec
      (.of (SeparableClosure (S.residueField x))) ⟶ Ua.1.toScheme :=
    IsOpenImmersion.lift Ua.1.ι s (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      rw [Subsingleton.elim z default]
      simpa [s, canonicalGeometricPointMap, Scheme.SpecToEquivOfField] using hxU)
  have hsU : sU ≫ Ua.1.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hsU_mem : sU default ∈ ⋃ i, Set.range (T.map i) := by
    rw [T.iUnion_range]
    trivial
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hsU_mem
  obtain ⟨l, hl, _⟩ := existsFacOfImmersion (T.map i) sU y hy
  let G : SmallEtaleAbelianSheaf Ua.1.toScheme :=
    (smallEtalePullback Ua.1.ι).obj F
  let eU : (geometricPointSmallEtale s).sheafFiber.obj F ≅
      (geometricPointSmallEtale sU).sheafFiber.obj G := by
    rw [← hsU]
    exact (geometricPointPullbackSheafFiberIso sU Ua.1.ι).app F
  let eT : (geometricPointSmallEtale sU).sheafFiber.obj G ≅
      (geometricPointSmallEtale l).sheafFiber.obj
        ((smallEtalePullback (T.map i)).obj G) := by
    rw [← hl]
    exact (geometricPointPullbackSheafFiberIso l (T.map i)).app G
  letI : Finite ((geometricPointSmallEtale l).sheafFiber (A := Ab.{u + 1}) |>.obj
      ((smallEtalePullback (T.map i)).obj G)) :=
    finiteLocallyConstant_geometricPoint_finite l (hT i)
  exact Finite.of_injective (eU.hom ≫ eT.hom)
    (ConcreteCategory.bijective_of_isIso (eU.hom ≫ eT.hom)).injective

theorem constructibleTorsion_geometricStalk_torsion
    {S : Scheme.{u}} (x : S) {F : SmallEtaleAbelianSheaf S}
    (hF : IsConstructibleTorsion F) :
    AddMonoid.IsTorsion ((geometricStalk x).obj F) := by
  letI : Finite ((geometricStalk x).obj F) :=
    constructibleTorsion_geometricStalk_finite x hF
  exact is_add_torsion_of_finite

end FiniteFields.Etale


