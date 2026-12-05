-- Prove2me | Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
-- name    : FiniteFields_Etale_FiniteConstantMorphism
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:38:06.069835+00:00
-- url     : https://prove2.me/theorems/429d3322-0ae1-48b1-9df5-ce4928696c91
-- title:
--   Local description of morphisms between finite constant sheaves
-- statement:
--   Let $X$ be a scheme, $A$ and $B$ finite abelian groups, and $\varphi\colon F\to G$ a morphism of abelian étale sheaves on $X$ together with isomorphisms $F\cong\underline A$ and $G\cong\underline B$ with the constant sheaves.
--
--   Then there is a jointly surjective étale family $\{U_k\to X\}$ and, for each $k$, a group homomorphism $h_k\colon A\to B$ such that the restriction of $\varphi$ to $U_k$ corresponds to the morphism of constant sheaves induced by $h_k$.
--
--   The bundle constructs the covering and the homomorphisms and proves the compatibility.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.5 (tag 095C), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local description of morphisms between finite constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry
open CategoryTheory.MorphismProperty

universe u

private abbrev ConstSheaf (X : Scheme.{u}) :=
  constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}

private def smallEtaleMap {X : Scheme.{u}} (U : SmallEtaleSite X) :
    SmallEtaleSite U.left ⥤ SmallEtaleSite X :=
  MorphismProperty.Over.map (P := @AlgebraicGeometry.Etale) (Q := ⊤) U.prop

private theorem smallEtale_hom_isEtale {X : Scheme.{u}}
    {V W : SmallEtaleSite X} (f : V ⟶ W) : AlgebraicGeometry.Etale f.left := by
  letI : AlgebraicGeometry.Etale W.hom := W.prop
  letI : AlgebraicGeometry.Etale (f.left ≫ W.hom) := f.w.symm ▸ V.prop
  exact MorphismProperty.of_postcomp @AlgebraicGeometry.Etale f.left W.hom W.prop (by infer_instance)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem smallEtaleMap_coverPreserving {X : Scheme.{u}} (U : SmallEtaleSite X) :
    CoverPreserving (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X)
      (smallEtaleMap U) := by
  letI : (MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ X).LocallyCoverDense
      (Scheme.etaleTopology.over X) :=
    Scheme.locallyCoverDense_of_le X (P := @AlgebraicGeometry.Etale)
      (Q := @AlgebraicGeometry.Etale) le_rfl
  letI : (MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ U.left).LocallyCoverDense
      (Scheme.etaleTopology.over U.left) :=
    Scheme.locallyCoverDense_of_le U.left (P := @AlgebraicGeometry.Etale)
      (Q := @AlgebraicGeometry.Etale) le_rfl
  letI : (MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ U.left).LocallyCoverDense
      (Scheme.etaleTopology.over
        ((Functor.id (Scheme.{u})).obj U.left)) := by
    change (MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ U.left).LocallyCoverDense
      (Scheme.etaleTopology.over U.left)
    exact Scheme.locallyCoverDense_of_le U.left (P := @AlgebraicGeometry.Etale)
      (Q := @AlgebraicGeometry.Etale) le_rfl
  constructor
  intro V S hS
  change S.functorPushforward
      (MorphismProperty.Over.map (P := @AlgebraicGeometry.Etale) (Q := ⊤) U.prop) ∈
    X.smallGrothendieckTopology @AlgebraicGeometry.Etale _
  rw [Functor.mem_restrictedTopology_iff]
  rw [← Sieve.functorPushforward_comp]
  change S.functorPushforward
      (MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ U.left ⋙
        CategoryTheory.Over.map U.hom) ∈
    (Scheme.etaleTopology.over X) _
  rw [Sieve.functorPushforward_comp]
  apply (GrothendieckTopology.over_map_coverPreserving
    (J := Scheme.etaleTopology) U.hom).cover_preserve
  exact Functor.mem_restrictedTopology_iff.mp hS

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem smallEtaleMap_compatiblePreserving {X : Scheme.{u}} (U : SmallEtaleSite X) :
    CompatiblePreserving (smallEtaleSiteTopology X) (smallEtaleMap U) := by
  constructor
  intro F Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h
  letI : AlgebraicGeometry.Etale Y₁.hom := Y₁.prop
  letI : AlgebraicGeometry.Etale f₁.left := smallEtale_hom_isEtale f₁
  let W' : SmallEtaleSite U.left :=
    MorphismProperty.Over.mk (P := @AlgebraicGeometry.Etale) (⊤)
      (f₁.left ≫ Y₁.hom) (by infer_instance)
  let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left
  have wg₁ := g₁.w
  change g₁.left ≫ Z.hom = Y₁.hom at wg₁
  have wg₂ := g₂.w
  change g₂.left ≫ Z.hom = Y₂.hom at wg₂
  have hw₂ : f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom := by
    have hh := congrArg (fun k => k.left) h
    change f₁.left ≫ g₁.left = f₂.left ≫ g₂.left at hh
    rw [← wg₁, ← wg₂]
    simpa only [Category.assoc] using congrArg (fun k => k ≫ Z.hom) hh.symm
  let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left hw₂
  have wf₁ := f₁.w
  change f₁.left ≫ Y₁.hom ≫ U.hom = W.hom at wf₁
  let e : (smallEtaleMap U).obj W' ≅ W :=
    MorphismProperty.Over.isoMk (Iso.refl W.left) (by
      dsimp [smallEtaleMap, W']
      simpa only [Category.id_comp, Category.assoc] using wf₁.symm)
  convert congr_arg (F.obj.map e.inv.op)
      (hx g₁' g₂' hg₁ hg₂ (by
        apply (MorphismProperty.Over.forget
          @AlgebraicGeometry.Etale ⊤ U.left).map_injective
        ext
        exact congrArg (fun k => k.left) h)) using 1
  all_goals
    dsimp [e, W', g₁', g₂', smallEtaleMap]
    rw [← Functor.map_comp_apply]
    apply ConcreteCategory.congr_hom
    congr 1

private instance smallEtaleMap_isContinuous {X : Scheme.{u}} (U : SmallEtaleSite X) :
    (smallEtaleMap U).IsContinuous
      (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (smallEtaleMap_compatiblePreserving U) (smallEtaleMap_coverPreserving U)

private def smallEtaleMapPullbackAdjunction {X : Scheme.{u}} (U : SmallEtaleSite X) :
    smallEtaleMap U ⊣ smallEtaleBaseChange U.hom := by
  change MorphismProperty.Over.map (P := @AlgebraicGeometry.Etale) (Q := ⊤) U.prop ⊣
    MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ U.hom
  exact MorphismProperty.Over.mapPullbackAdj
    @AlgebraicGeometry.Etale ⊤ U.hom U.prop trivial

private def smallEtaleRestriction {X : Scheme.{u}} (U : SmallEtaleSite X) :
    SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf U.left :=
  (smallEtaleMap U).sheafPushforwardContinuous Ab.{u + 1}
    (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X)

private def smallEtaleRestrictionPushforwardAdjunction
    {X : Scheme.{u}} (U : SmallEtaleSite X) :
    smallEtaleRestriction U ⊣ smallEtalePushforward U.hom := by
  letI : (smallEtaleBaseChange U.hom).IsContinuous
      (smallEtaleSiteTopology X) (smallEtaleSiteTopology U.left) := by
    change (smallEtaleBaseChange U.hom).IsContinuous
      (smallEtaleSiteTopology ((Functor.fromPUnit X).obj U.right))
      (smallEtaleSiteTopology ((Functor.id (Scheme.{u})).obj U.left))
    infer_instance
  change smallEtaleRestriction U ⊣
    (smallEtaleBaseChange U.hom).sheafPushforwardContinuous Ab.{u + 1}
      (smallEtaleSiteTopology X) (smallEtaleSiteTopology U.left)
  exact (smallEtaleMapPullbackAdjunction U).sheafPushforwardContinuous
    (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X)

private def smallEtalePullbackRestrictionIso {X : Scheme.{u}} (U : SmallEtaleSite X) :
    smallEtalePullback U.hom ≅ smallEtaleRestriction U :=
  (smallEtalePullbackPushforwardAdjunction U.hom).leftAdjointUniq
    (smallEtaleRestrictionPushforwardAdjunction U)

private def smallEtaleMapTerminalIso {X : Scheme.{u}} (U : SmallEtaleSite X) :
    (smallEtaleMap U).obj (⊤_ SmallEtaleSite U.left) ≅ U :=
  let idU : SmallEtaleSite U.left :=
    MorphismProperty.Over.mk (P := @AlgebraicGeometry.Etale) ⊤ (𝟙 U.left)
      (MorphismProperty.id_mem _ _)
  let r : (⊤_ SmallEtaleSite U.left) ⟶ idU :=
    MorphismProperty.Over.homMk (⊤_ SmallEtaleSite U.left).hom (by
      dsimp [idU]
      exact Category.comp_id _)
  let s : idU ⟶ (⊤_ SmallEtaleSite U.left) := terminalIsTerminal.from idU
  let e : ((smallEtaleMap U).obj (⊤_ SmallEtaleSite U.left)).left ≅ U.left :=
    { hom := (⊤_ SmallEtaleSite U.left).hom
      inv := s.left
      hom_inv_id := by
        have hs : r ≫ s = 𝟙 _ := terminalIsTerminal.hom_ext _ _
        exact congrArg (fun k ↦ k.left) hs
      inv_hom_id := by
        have hs := s.w
        change s.left ≫ (⊤_ SmallEtaleSite U.left).hom = 𝟙 U.left at hs
        exact hs }
  MorphismProperty.Over.isoMk e (by
    dsimp [smallEtaleMap, e]
    rfl)

private def smallEtaleRestrictionTerminalIso {X : Scheme.{u}} (U : SmallEtaleSite X)
    (F : SmallEtaleAbelianSheaf X) :
    ((smallEtaleRestriction U).obj F).obj.obj (op (⊤_ SmallEtaleSite U.left)) ≅
      F.obj.obj (op U) :=
  (F.obj.mapIso (smallEtaleMapTerminalIso U).op).symm

private theorem smallEtaleRestrictionTerminalIso_naturality
    {X : Scheme.{u}} (U : SmallEtaleSite X) {F G : SmallEtaleAbelianSheaf X} (f : F ⟶ G) :
    ((sheafSections (smallEtaleSiteTopology U.left) Ab.{u + 1}).obj
          (op (⊤_ SmallEtaleSite U.left))).map ((smallEtaleRestriction U).map f) ≫
        (smallEtaleRestrictionTerminalIso U G).hom =
      (smallEtaleRestrictionTerminalIso U F).hom ≫ f.hom.app (op U) := by
  change f.hom.app _ ≫ G.obj.map (smallEtaleMapTerminalIso U).op.inv =
    F.obj.map (smallEtaleMapTerminalIso U).op.inv ≫ f.hom.app _
  exact (f.hom.naturality (smallEtaleMapTerminalIso U).op.inv).symm

private def smallEtaleRestrictionConstantAdjunction {X : Scheme.{u}} (U : SmallEtaleSite X) :
    ConstSheaf X ⋙ smallEtaleRestriction U ⊣
      (sheafSections (smallEtaleSiteTopology U.left) Ab.{u + 1}).obj
        (op (⊤_ SmallEtaleSite U.left)) :=
  ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal).comp
      (smallEtaleRestrictionPushforwardAdjunction U)).ofNatIsoRight
    (smallEtalePushforwardTerminalSectionsIso U.hom)

private def smallEtaleRestrictionConstantIso {X : Scheme.{u}} (U : SmallEtaleSite X) :
    ConstSheaf X ⋙ smallEtaleRestriction U ≅ ConstSheaf U.left :=
  (smallEtaleRestrictionConstantAdjunction U).leftAdjointUniq
    (constantSheafAdj (smallEtaleSiteTopology U.left) Ab.{u + 1} terminalIsTerminal)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem smallEtaleRestrictionConstantAdjunction_unit_terminal
    {X : Scheme.{u}} (U : SmallEtaleSite X) (A : Ab.{u + 1}) :
    (smallEtaleRestrictionConstantAdjunction U).unit.app A ≫
        (smallEtaleRestrictionTerminalIso U ((ConstSheaf X).obj A)).hom =
      (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1}
          terminalIsTerminal).unit.app A ≫
        ((ConstSheaf X).obj A).obj.map (terminalIsTerminal.from U).op := by
  dsimp [smallEtaleRestrictionConstantAdjunction,
    smallEtaleRestrictionPushforwardAdjunction, smallEtaleRestrictionTerminalIso,
    smallEtaleRestriction]
  rw [Adjunction.comp_unit_app]
  have hu := Adjunction.sheafPushforwardContinuous_unit_app_hom_app
    (smallEtaleMapPullbackAdjunction U)
    (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X)
    ((ConstSheaf X).obj A) (op (⊤_ SmallEtaleSite X))
  change (((constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1}
          terminalIsTerminal).unit.app A ≫
        (((smallEtaleMapPullbackAdjunction U).sheafPushforwardContinuous
            (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X)).unit.app
              ((ConstSheaf X).obj A)).hom.app (op (⊤_ SmallEtaleSite X))) ≫
      (smallEtalePushforwardTerminalSectionsIso U.hom).hom.app
        ((smallEtaleRestriction U).obj ((ConstSheaf X).obj A))) ≫
      (smallEtaleRestrictionTerminalIso U ((ConstSheaf X).obj A)).hom = _
  rw [Category.assoc, Category.assoc]
  rw [hu]
  dsimp [smallEtalePushforwardTerminalSectionsIso,
    smallEtaleRestrictionTerminalIso, smallEtaleMapTerminalIso]
  dsimp [smallEtaleRestriction]
  congr 1
  rw [← Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, Quiver.Hom.unop_op]
  apply terminalIsTerminal.hom_ext

private theorem constantSheaf_hom_eq_of_terminal
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    (f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B) (a : A ⟶ B)
    (h :
      (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal).unit.app A ≫
          ((sheafSections (smallEtaleSiteTopology X) Ab.{u + 1}).obj
            (op (⊤_ SmallEtaleSite X))).map f =
        (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal).unit.app A ≫
          ((sheafSections (smallEtaleSiteTopology X) Ab.{u + 1}).obj
            (op (⊤_ SmallEtaleSite X))).map ((ConstSheaf X).map a)) :
    f = (ConstSheaf X).map a := by
  let adj := constantSheafAdj
    (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal
  apply (adj.homEquiv A ((ConstSheaf X).obj B)).injective
  simpa only [Adjunction.homEquiv_unit, Functor.id_obj] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem localized_restriction_morphism
    {X : Scheme.{u}} (U : SmallEtaleSite X) {A B : Ab.{u + 1}}
    (f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B) (a : A ⟶ B)
    (h :
      (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1}
            terminalIsTerminal).unit.app A ≫
          f.hom.app (op (⊤_ SmallEtaleSite X)) ≫
          ((ConstSheaf X).obj B).obj.map (terminalIsTerminal.from U).op =
        (Functor.id Ab.{u + 1}).map a ≫
          (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1}
            terminalIsTerminal).unit.app B ≫
          ((ConstSheaf X).obj B).obj.map (terminalIsTerminal.from U).op) :
    (smallEtaleRestriction U).map f ≫
        (smallEtaleRestrictionConstantIso U).hom.app B =
      (smallEtaleRestrictionConstantIso U).hom.app A ≫
        (ConstSheaf U.left).map a := by
  let adjR := smallEtaleRestrictionConstantAdjunction U
  let adjU := constantSheafAdj
    (smallEtaleSiteTopology U.left) Ab.{u + 1} terminalIsTerminal
  let e := adjR.leftAdjointUniq adjU
  have hlocal :
      adjR.unit.app A ≫
          ((sheafSections (smallEtaleSiteTopology U.left) Ab.{u + 1}).obj
            (op (⊤_ SmallEtaleSite U.left))).map ((smallEtaleRestriction U).map f) =
        (Functor.id Ab.{u + 1}).map a ≫ adjR.unit.app B := by
    apply (cancel_mono (smallEtaleRestrictionTerminalIso U ((ConstSheaf X).obj B)).hom).1
    simp only [Category.assoc]
    rw [smallEtaleRestrictionTerminalIso_naturality]
    rw [← Category.assoc,
      smallEtaleRestrictionConstantAdjunction_unit_terminal U A]
    rw [smallEtaleRestrictionConstantAdjunction_unit_terminal U B]
    rw [Category.assoc]
    rw [f.hom.naturality]
    simpa only [Category.assoc] using h
  let psi : (ConstSheaf U.left).obj A ⟶ (ConstSheaf U.left).obj B :=
    e.inv.app A ≫ (smallEtaleRestriction U).map f ≫ e.hom.app B
  have hpsi : psi = (ConstSheaf U.left).map a := by
    apply constantSheaf_hom_eq_of_terminal psi a
    let eU := (sheafSections (smallEtaleSiteTopology U.left) Ab.{u + 1}).obj
      (op (⊤_ SmallEtaleSite U.left))
    change adjU.unit.app A ≫ eU.map psi =
      adjU.unit.app A ≫ eU.map ((ConstSheaf U.left).map a)
    have hrA :
        ((adjR.leftAdjointUniq adjU).hom.app A).hom.app
              (op (⊤_ SmallEtaleSite U.left)) ≫
            ((adjR.leftAdjointUniq adjU).inv.app A).hom.app
              (op (⊤_ SmallEtaleSite U.left)) =
            𝟙 (((smallEtaleRestriction U).obj ((ConstSheaf X).obj A)).obj.obj
              (op (⊤_ SmallEtaleSite U.left))) := by
      have hh := congrArg (fun k ↦ k.hom.app (op (⊤_ SmallEtaleSite U.left)))
        ((adjR.leftAdjointUniq adjU).hom_inv_id_app A)
      dsimp at hh
      exact hh
    have hrB : adjR.unit.app B ≫
        ((sheafSections (smallEtaleSiteTopology U.left) Ab.{u + 1}).obj
          (op (⊤_ SmallEtaleSite U.left))).map
            ((adjR.leftAdjointUniq adjU).hom.app B) = adjU.unit.app B :=
      Adjunction.unit_leftAdjointUniq_hom_app adjR adjU B
    calc
      adjU.unit.app A ≫ eU.map psi =
          adjR.unit.app A ≫ eU.map ((smallEtaleRestriction U).map f) ≫
            eU.map (e.hom.app B) := by
              rw [← Adjunction.unit_leftAdjointUniq_hom_app adjR adjU A]
              dsimp [psi]
              rw [Functor.map_comp, Functor.map_comp]
              dsimp [e, eU]
              slice_lhs 2 3 => rw [hrA]
              slice_lhs 2 3 => rw [Category.id_comp]
      _ = (Functor.id Ab.{u + 1}).map a ≫ adjR.unit.app B ≫
            eU.map (e.hom.app B) := by
              simpa only [Category.assoc] using congrArg
                (fun k ↦ k ≫ eU.map (e.hom.app B)) hlocal
      _ = (Functor.id Ab.{u + 1}).map a ≫ adjU.unit.app B := by
            simpa only [e, Category.assoc] using congrArg
              (fun k ↦ (Functor.id Ab.{u + 1}).map a ≫ k)
              hrB
      _ = adjU.unit.app A ≫ eU.map ((ConstSheaf U.left).map a) :=
            adjU.unit.naturality a
  change (smallEtaleRestriction U).map f ≫ e.hom.app B =
    e.hom.app A ≫ (ConstSheaf U.left).map a
  apply (cancel_epi (e.app A).inv).1
  simpa [psi, Category.assoc] using hpsi

private abbrev ConstPresheaf (X : Scheme.{u}) (A : Ab.{u + 1}) :
    (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1} :=
  (Functor.const (SmallEtaleSite X)ᵒᵖ).obj A

private abbrev constToSheaf (X : Scheme.{u}) (A : Ab.{u + 1}) :
    ConstPresheaf X A ⟶ ((ConstSheaf X).obj A).obj :=
  toSheafify (smallEtaleSiteTopology X) (ConstPresheaf X A)

private def universalConstantSection {X : Scheme.{u}} (A : Ab.{u + 1}) :
    A ⟶ ((ConstSheaf X).obj A).obj.obj (op (⊤_ SmallEtaleSite X)) :=
  (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1}
    terminalIsTerminal).unit.app A

private def mappedConstantSection {X : Scheme.{u}} {A B : Ab.{u + 1}}
    (f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B) (a : ToType A) :
    ToType (((ConstSheaf X).obj B).obj.obj (op (⊤_ SmallEtaleSite X))) :=
  f.hom.app _ (universalConstantSection A a)

private def identitySmallEtale (X : Scheme.{u}) : SmallEtaleSite X :=
  MorphismProperty.Over.mk (P := @AlgebraicGeometry.Etale) ⊤ (𝟙 X)
    (MorphismProperty.id_mem _ _)

private def mappedConstantSectionAtIdentity
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    (f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B) (a : ToType A) :
    ToType (((ConstSheaf X).obj B).obj.obj (op (identitySmallEtale X))) :=
  ((ConstSheaf X).obj B).obj.map
    (terminalIsTerminal.from (identitySmallEtale X)).op (mappedConstantSection f a)

private structure ConstantMorphismFirstStage
    (X : Scheme.{u}) (A B : Ab.{u + 1})
    (f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B) where
  cover : Scheme.Cover.{u}
    (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X
  over : cover.Over X
  etaleOver (j : cover.I₀) : AlgebraicGeometry.Etale (cover.X j ↘ X) := by infer_instance
  lift (j : cover.I₀) (a : ToType A) : ToType B
  lift_spec :
    letI := over
    ∀ (j : cover.I₀) (a : ToType A),
      (constToSheaf X B).app
          (op ((cover.X j).asOverProp X (etaleOver j))) (lift j a) =
        ((ConstSheaf X).obj B).obj.map
          ((cover.f j).asOverProp (hX := etaleOver j)
            (hY := (identitySmallEtale X).prop) X).op
          (mappedConstantSectionAtIdentity f a)

private noncomputable def constantMorphismFirstStage
    {X : Scheme.{u}} (A B : Ab.{u + 1}) [Finite (ToType A)]
    (f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B) :
    ConstantMorphismFirstStage X A B f := by
  let s : ToType A →
      ToType (((ConstSheaf X).obj B).obj.obj (op (identitySmallEtale X))) :=
    mappedConstantSectionAtIdentity f
  letI : Presheaf.IsLocallySurjective (smallEtaleSiteTopology X)
      (constToSheaf X B) := by
    change Presheaf.IsLocallySurjective (smallEtaleSiteTopology X)
      (toSheafify (smallEtaleSiteTopology X) (ConstPresheaf X B))
    infer_instance
  let H := finiteLocalSectionRefinement (U := identitySmallEtale X)
    (constToSheaf X B) s
  let 𝒰 := Classical.choose H
  let H₁ := Classical.choose_spec H
  let h𝒰 := Classical.choose H₁
  let H₂ := Classical.choose_spec H₁
  let p := Classical.choose H₂
  let hLift := Classical.choose_spec H₂
  letI := h𝒰
  refine
    { cover := 𝒰
      over := h𝒰
      etaleOver := p
      lift := fun j a ↦ Classical.choose (hLift j a)
      lift_spec := ?_ }
  intro j a
  exact (Classical.choose_spec (hLift j a))

private def coefficientRelationLeft
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀) :
    Option (ToType A × ToType A) → ToType B
  | none => D.lift j 0
  | some (a, b) => D.lift j (a + b)

private def coefficientRelationRight
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀) :
    Option (ToType A × ToType A) → ToType B
  | none => 0
  | some (a, b) => D.lift j a + D.lift j b

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem coefficientRelation_image_eq
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀)
    (r : Option (ToType A × ToType A)) :
    letI := D.over
    (constToSheaf X B).app
        (op ((D.cover.X j).asOverProp X (D.etaleOver j)))
        (coefficientRelationLeft D j r) =
      (constToSheaf X B).app
        (op ((D.cover.X j).asOverProp X (D.etaleOver j)))
        (coefficientRelationRight D j r) := by
  letI := D.over
  cases r with
  | none =>
      dsimp [coefficientRelationLeft, coefficientRelationRight]
      calc
        _ = ((ConstSheaf X).obj B).obj.map
              ((D.cover.f j).asOverProp (hX := D.etaleOver j)
                (hY := (identitySmallEtale X).prop) X).op
              (mappedConstantSectionAtIdentity f 0) := D.lift_spec j 0
        _ = 0 := by
          simp [mappedConstantSectionAtIdentity, mappedConstantSection,
            universalConstantSection]
        _ = (constToSheaf X B).app
              (op ((D.cover.X j).asOverProp X (D.etaleOver j))) 0 := by simp
  | some r =>
      rcases r with ⟨a, b⟩
      dsimp [coefficientRelationLeft, coefficientRelationRight]
      calc
        _ = ((ConstSheaf X).obj B).obj.map
              ((D.cover.f j).asOverProp (hX := D.etaleOver j)
                (hY := (identitySmallEtale X).prop) X).op
              (mappedConstantSectionAtIdentity f (a + b)) := D.lift_spec j (a + b)
        _ = ((ConstSheaf X).obj B).obj.map
                ((D.cover.f j).asOverProp (hX := D.etaleOver j)
                  (hY := (identitySmallEtale X).prop) X).op
                (mappedConstantSectionAtIdentity f a) +
              ((ConstSheaf X).obj B).obj.map
                ((D.cover.f j).asOverProp (hX := D.etaleOver j)
                  (hY := (identitySmallEtale X).prop) X).op
                (mappedConstantSectionAtIdentity f b) := by
          simp [mappedConstantSectionAtIdentity, mappedConstantSection,
            universalConstantSection]
        _ = (constToSheaf X B).app
                (op ((D.cover.X j).asOverProp X (D.etaleOver j))) (D.lift j a) +
              (constToSheaf X B).app
                (op ((D.cover.X j).asOverProp X (D.etaleOver j))) (D.lift j b) := by
          rw [D.lift_spec j a, D.lift_spec j b]
        _ = (constToSheaf X B).app
              (op ((D.cover.X j).asOverProp X (D.etaleOver j)))
              (D.lift j a + D.lift j b) := by simp

private structure ConstantMorphismSecondStage
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀) where
  cover : Scheme.Cover.{u}
    (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) (D.cover.X j)
  over :
    letI := D.over
    cover.Over X
  etaleOver :
    letI := D.over
    letI := over
    ∀ (l : cover.I₀), AlgebraicGeometry.Etale (cover.X l ↘ X)
  relations :
    letI := D.over
    letI := over
    ∀ (l : cover.I₀) (r : Option (ToType A × ToType A)),
      (ConstPresheaf X B).map
          ((cover.f l).asOverProp
            (hX := etaleOver l) (hY := D.etaleOver j) X).op
          (coefficientRelationLeft D j r) =
        (ConstPresheaf X B).map
          ((cover.f l).asOverProp
            (hX := etaleOver l) (hY := D.etaleOver j) X).op
          (coefficientRelationRight D j r)

private noncomputable def constantMorphismSecondStage
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    [Finite (ToType A)]
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀) :
    ConstantMorphismSecondStage D j := by
  letI := D.over
  let U : SmallEtaleSite X :=
    (D.cover.X j).asOverProp X (D.etaleOver j)
  letI : Presheaf.IsLocallyInjective (smallEtaleSiteTopology X)
      (constToSheaf X B) := by
    change Presheaf.IsLocallyInjective (smallEtaleSiteTopology X)
      (toSheafify (smallEtaleSiteTopology X) (ConstPresheaf X B))
    infer_instance
  let H := finiteLocalEqualityRefinement (U := U) (constToSheaf X B)
    (coefficientRelationLeft D j) (coefficientRelationRight D j)
    (coefficientRelation_image_eq D j)
  let 𝒱 := Classical.choose H
  let H₁ := Classical.choose_spec H
  let h𝒱 := Classical.choose H₁
  let H₂ := Classical.choose_spec H₁
  let p := Classical.choose H₂
  let hRelations := Classical.choose_spec H₂
  letI := h𝒱
  refine
    { cover := 𝒱
      over := h𝒱
      etaleOver := p
      relations := ?_ }
  intro l r
  exact hRelations l r

private theorem secondStage_lift_add
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀)
    (E : ConstantMorphismSecondStage D j) (l : E.cover.I₀)
    (a b : ToType A) :
    D.lift j (a + b) = D.lift j a + D.lift j b := by
  letI := D.over
  letI := E.over
  have h := E.relations l (some (a, b))
  change D.lift j (a + b) = D.lift j a + D.lift j b at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem final_lift_spec
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀)
    (E : ConstantMorphismSecondStage D j) (l : E.cover.I₀)
    (a : ToType A) :
    letI := D.over
    letI := E.over
    (constToSheaf X B).app
        (op ((E.cover.X l).asOverProp X (E.etaleOver l))) (D.lift j a) =
      ((ConstSheaf X).obj B).obj.map
        (terminalIsTerminal.from
          ((E.cover.X l).asOverProp X (E.etaleOver l))).op
        (mappedConstantSection f a) := by
  letI := D.over
  letI := E.over
  let V : SmallEtaleSite X :=
    (E.cover.X l).asOverProp X (E.etaleOver l)
  let U : SmallEtaleSite X :=
    (D.cover.X j).asOverProp X (D.etaleOver j)
  let g : V ⟶ U :=
    (E.cover.f l).asOverProp
      (hX := E.etaleOver l) (hY := D.etaleOver j) X
  have hnat := NatTrans.naturality_apply (constToSheaf X B) g.op (D.lift j a)
  calc
    (constToSheaf X B).app (op V) (D.lift j a) =
        (constToSheaf X B).app (op V)
          ((ConstPresheaf X B).map g.op (D.lift j a)) := by
            simp [ConstPresheaf]
    _ = ((ConstSheaf X).obj B).obj.map g.op
          ((constToSheaf X B).app (op U) (D.lift j a)) := hnat
    _ = ((ConstSheaf X).obj B).obj.map g.op
          (((ConstSheaf X).obj B).obj.map
            ((D.cover.f j).asOverProp
              (hX := D.etaleOver j) (hY := (identitySmallEtale X).prop) X).op
            (mappedConstantSectionAtIdentity f a)) := by
              exact congrArg
                (fun z ↦ ((ConstSheaf X).obj B).obj.map g.op z)
                (D.lift_spec j a)
    _ = ((ConstSheaf X).obj B).obj.map
          (terminalIsTerminal.from V).op (mappedConstantSection f a) := by
            let t := terminalIsTerminal.from (identitySmallEtale X)
            let h : U ⟶ identitySmallEtale X :=
              (D.cover.f j).asOverProp
                (hX := D.etaleOver j) (hY := (identitySmallEtale X).prop) X
            dsimp [mappedConstantSectionAtIdentity]
            calc
              ((ConstSheaf X).obj B).obj.map g.op
                  (((ConstSheaf X).obj B).obj.map h.op
                    (((ConstSheaf X).obj B).obj.map t.op
                      (mappedConstantSection f a))) =
                ((ConstSheaf X).obj B).obj.map (h.op ≫ g.op)
                  (((ConstSheaf X).obj B).obj.map t.op
                    (mappedConstantSection f a)) :=
                  (((ConstSheaf X).obj B).obj.map_comp_apply
                    h.op g.op
                    (((ConstSheaf X).obj B).obj.map t.op
                      (mappedConstantSection f a))).symm
              _ =
                ((ConstSheaf X).obj B).obj.map
                    (t.op ≫ (h.op ≫ g.op)) (mappedConstantSection f a) :=
                  (((ConstSheaf X).obj B).obj.map_comp_apply
                    t.op (h.op ≫ g.op) (mappedConstantSection f a)).symm
              _ = ((ConstSheaf X).obj B).obj.map
                    (terminalIsTerminal.from V).op (mappedConstantSection f a) := by
                  have harrow : t.op ≫ h.op ≫ g.op =
                      (terminalIsTerminal.from V).op := by
                    apply Quiver.Hom.unop_inj
                    simp only [unop_comp, Quiver.Hom.unop_op]
                    apply terminalIsTerminal.hom_ext
                  exact congrArg
                    (fun q ↦ ((ConstSheaf X).obj B).obj.map q
                      (mappedConstantSection f a)) harrow

private theorem universalConstantSection_restrict
    {X : Scheme.{u}} (U : SmallEtaleSite X) (B : Ab.{u + 1}) (b : ToType B) :
    ((ConstSheaf X).obj B).obj.map (terminalIsTerminal.from U).op
        (universalConstantSection B b) =
      (constToSheaf X B).app (op U) b := by
  have hnat := NatTrans.naturality_apply (constToSheaf X B)
    (terminalIsTerminal.from U).op b
  change (constToSheaf X B).app (op U) b =
    ((ConstSheaf X).obj B).obj.map (terminalIsTerminal.from U).op
      ((constToSheaf X B).app (op (⊤_ SmallEtaleSite X)) b) at hnat
  exact hnat.symm

private noncomputable def localizedCoefficientHom
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀)
    (E : ConstantMorphismSecondStage D j) (l : E.cover.I₀) : A ⟶ B :=
  AddCommGrpCat.ofHom <| AddMonoidHom.mk' (D.lift j)
    (secondStage_lift_add D j E l)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem final_restriction_morphism
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀)
    (E : ConstantMorphismSecondStage D j) (l : E.cover.I₀) :
    letI := D.over
    letI := E.over
    let V : SmallEtaleSite X :=
      (E.cover.X l).asOverProp X (E.etaleOver l)
    (smallEtaleRestriction V).map f ≫
        (smallEtaleRestrictionConstantIso V).hom.app B =
      (smallEtaleRestrictionConstantIso V).hom.app A ≫
        (ConstSheaf V.left).map (localizedCoefficientHom D j E l) := by
  letI := D.over
  letI := E.over
  let V : SmallEtaleSite X :=
    (E.cover.X l).asOverProp X (E.etaleOver l)
  apply localized_restriction_morphism V f (localizedCoefficientHom D j E l)
  ext a
  change ((ConstSheaf X).obj B).obj.map (terminalIsTerminal.from V).op
      (mappedConstantSection f a) =
    ((ConstSheaf X).obj B).obj.map (terminalIsTerminal.from V).op
      (universalConstantSection B (D.lift j a))
  rw [universalConstantSection_restrict]
  exact (final_lift_spec D j E l a).symm

private def smallEtalePullbackConstantAdjunction'
    {X : Scheme.{u}} (U : SmallEtaleSite X) :
    ConstSheaf X ⋙ smallEtalePullback U.hom ⊣
      (sheafSections (smallEtaleSiteTopology U.left) Ab.{u + 1}).obj
        (op (⊤_ SmallEtaleSite U.left)) :=
  ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1}
      terminalIsTerminal).comp (smallEtalePullbackPushforwardAdjunction U.hom)).ofNatIsoRight
    (smallEtalePushforwardTerminalSectionsIso U.hom)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackRestrictionConstantIso_hom_app
    {X : Scheme.{u}} (U : SmallEtaleSite X) (A : Ab.{u + 1}) :
    (smallEtalePullbackRestrictionIso U).hom.app ((ConstSheaf X).obj A) ≫
        (smallEtaleRestrictionConstantIso U).hom.app A =
      (smallEtalePullbackConstantIso U.hom).hom.app A := by
  let adjP := smallEtalePullbackConstantAdjunction' U
  let adjR := smallEtaleRestrictionConstantAdjunction U
  let adjU := constantSheafAdj
    (smallEtaleSiteTopology U.left) Ab.{u + 1} terminalIsTerminal
  have hPR :
      (smallEtalePullbackRestrictionIso U).hom.app ((ConstSheaf X).obj A) =
        (adjP.leftAdjointUniq adjR).hom.app A := by
    apply (adjP.homEquiv A _).injective
    calc
      adjP.homEquiv A _
          ((smallEtalePullbackRestrictionIso U).hom.app ((ConstSheaf X).obj A)) =
        adjR.unit.app A := by
          rw [Adjunction.homEquiv_unit]
          dsimp [adjP, smallEtalePullbackConstantAdjunction', adjR,
            smallEtaleRestrictionConstantAdjunction]
          rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app]
          have hNat :
              (smallEtalePushforwardTerminalSectionsIso U.hom).hom.app
                    ((smallEtalePullback U.hom).obj ((ConstSheaf X).obj A)) ≫
                  ((smallEtalePullbackRestrictionIso U).hom.app
                    ((ConstSheaf X).obj A)).hom.app
                    (op (⊤_ SmallEtaleSite U.left)) =
                ((sheafSections (smallEtaleSiteTopology X) Ab.{u + 1}).obj
                    (op (⊤_ SmallEtaleSite X))).map
                    ((smallEtalePushforward U.hom).map
                      ((smallEtalePullbackRestrictionIso U).hom.app
                        ((ConstSheaf X).obj A))) ≫
                  (smallEtalePushforwardTerminalSectionsIso U.hom).hom.app
                    ((smallEtaleRestriction U).obj ((ConstSheaf X).obj A)) := by
            exact ((smallEtalePushforwardTerminalSectionsIso U.hom).hom.naturality
              ((smallEtalePullbackRestrictionIso U).hom.app
                ((ConstSheaf X).obj A))).symm
          have hUnit :
              (smallEtalePullbackPushforwardAdjunction U.hom).unit.app
                    ((ConstSheaf X).obj A) ≫
                  (smallEtalePushforward U.hom).map
                    ((smallEtalePullbackRestrictionIso U).hom.app
                      ((ConstSheaf X).obj A)) =
                (smallEtaleRestrictionPushforwardAdjunction U).unit.app
                  ((ConstSheaf X).obj A) :=
            Adjunction.unit_leftAdjointUniq_hom_app
              (smallEtalePullbackPushforwardAdjunction U.hom)
              (smallEtaleRestrictionPushforwardAdjunction U) ((ConstSheaf X).obj A)
          slice_lhs 3 4 =>
            rw [hNat]
          slice_lhs 2 3 =>
            rw [← Functor.map_comp, hUnit]
          simp only [Category.assoc]
      _ = adjP.homEquiv A _ ((adjP.leftAdjointUniq adjR).hom.app A) :=
        (Adjunction.homEquiv_leftAdjointUniq_hom_app adjP adjR A).symm
  rw [hPR]
  change (adjP.leftAdjointUniq adjR).hom.app A ≫
      (adjR.leftAdjointUniq adjU).hom.app A =
    (adjP.leftAdjointUniq adjU).hom.app A
  exact Adjunction.leftAdjointUniq_trans_app adjP adjR adjU A

private theorem final_pullback_morphism
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀)
    (E : ConstantMorphismSecondStage D j) (l : E.cover.I₀) :
    letI := D.over
    letI := E.over
    let V : SmallEtaleSite X :=
      (E.cover.X l).asOverProp X (E.etaleOver l)
    (smallEtalePullback V.hom).map f ≫
        (smallEtalePullbackConstantIso V.hom).hom.app B =
      (smallEtalePullbackConstantIso V.hom).hom.app A ≫
        (ConstSheaf V.left).map (localizedCoefficientHom D j E l) := by
  letI := D.over
  letI := E.over
  let V : SmallEtaleSite X :=
    (E.cover.X l).asOverProp X (E.etaleOver l)
  let q := smallEtalePullbackRestrictionIso V
  change (smallEtalePullback V.hom).map f ≫
      (smallEtalePullbackConstantIso V.hom).hom.app B =
    (smallEtalePullbackConstantIso V.hom).hom.app A ≫
      (ConstSheaf V.left).map (localizedCoefficientHom D j E l)
  let pf := (smallEtalePullback V.hom).map f
  let qA := q.hom.app ((ConstSheaf X).obj A)
  let qB := q.hom.app ((ConstSheaf X).obj B)
  let rf := (smallEtaleRestriction V).map f
  let rA := (smallEtaleRestrictionConstantIso V).hom.app A
  let rB := (smallEtaleRestrictionConstantIso V).hom.app B
  let cf := (ConstSheaf V.left).map (localizedCoefficientHom D j E l)
  let cA := (smallEtalePullbackConstantIso V.hom).hom.app A
  let cB := (smallEtalePullbackConstantIso V.hom).hom.app B
  have hcB : qB ≫ rB = cB := pullbackRestrictionConstantIso_hom_app V B
  have hcA : qA ≫ rA = cA := pullbackRestrictionConstantIso_hom_app V A
  have hq : pf ≫ qB = qA ≫ rf := q.hom.naturality f
  have hr : rf ≫ rB = rA ≫ cf := final_restriction_morphism D j E l
  have h0 : pf ≫ cB = pf ≫ (qB ≫ rB) :=
    congrArg (fun z ↦ pf ≫ z) hcB.symm
  have h1 : pf ≫ (qB ≫ rB) = (pf ≫ qB) ≫ rB :=
    (Category.assoc pf qB rB).symm
  have h2 : (pf ≫ qB) ≫ rB = (qA ≫ rf) ≫ rB :=
    congrArg (fun z ↦ z ≫ rB) hq
  have h3 : (qA ≫ rf) ≫ rB = qA ≫ (rf ≫ rB) :=
    Category.assoc qA rf rB
  have h4 : qA ≫ (rf ≫ rB) = qA ≫ (rA ≫ cf) :=
    congrArg (fun z ↦ qA ≫ z) hr
  have h5 : qA ≫ (rA ≫ cf) = (qA ≫ rA) ≫ cf :=
    (Category.assoc qA rA cf).symm
  have h6 : (qA ≫ rA) ≫ cf = cA ≫ cf :=
    congrArg (fun z ↦ z ≫ cf) hcA
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))

private theorem final_structure_morphism_eq
    {X : Scheme.{u}} {A B : Ab.{u + 1}}
    {f : (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B}
    (D : ConstantMorphismFirstStage X A B f) (j : D.cover.I₀)
    (E : ConstantMorphismSecondStage D j) (l : E.cover.I₀) :
    letI := D.over
    letI := E.over
    ((E.cover.X l).asOverProp X (E.etaleOver l)).hom =
      E.cover.f l ≫ D.cover.f j := by
  letI := D.over
  letI := E.over
  have hE := (inferInstance : (E.cover.f l).IsOver X).comp_over
  have hD := (inferInstance : (D.cover.f j).IsOver X).comp_over
  change (E.cover.X l ↘ X) = E.cover.f l ≫ D.cover.f j
  rw [← hE]
  rw [← hD]
  have hX : (X ↘ X) = 𝟙 X := rfl
  rw [hX, Category.comp_id]

private def presentedConstantMorphism
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) (A B : Ab.{u + 1})
    (eF : F ≅ (ConstSheaf X).obj A) (eG : G ≅ (ConstSheaf X).obj B) :
    (ConstSheaf X).obj A ⟶ (ConstSheaf X).obj B :=
  eF.inv ≫ φ ≫ eG.hom

/-- A jointly surjective étale covering on which a morphism between sheaves presented as finite constant sheaves is induced by homomorphisms of the coefficient groups. -/
noncomputable def finiteConstantMorphismRefinement
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) (A B : Ab.{u + 1})
    [Finite (ToType A)] [Finite (ToType B)]
    (eF : F ≅ (ConstSheaf X).obj A) (eG : G ≅ (ConstSheaf X).obj B) :
    Scheme.Cover.{u}
      (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X :=
  let f := presentedConstantMorphism φ A B eF eG
  let D := constantMorphismFirstStage A B f
  D.cover.bind fun j ↦ (constantMorphismSecondStage D j).cover

/-- The homomorphism of coefficient groups describing the morphism on a member of the covering `finiteConstantMorphismRefinement`. -/
noncomputable def finiteConstantMorphismRefinement_hom
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) (A B : Ab.{u + 1})
    [Finite (ToType A)] [Finite (ToType B)]
    (eF : F ≅ (ConstSheaf X).obj A) (eG : G ≅ (ConstSheaf X).obj B)
    (k : (finiteConstantMorphismRefinement φ A B eF eG).I₀) : A ⟶ B :=
  let f := presentedConstantMorphism φ A B eF eG
  let D := constantMorphismFirstStage A B f
  let E := constantMorphismSecondStage D k.1
  localizedCoefficientHom D k.1 E k.2

theorem finiteConstantMorphismRefinement_commutes
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) (A B : Ab.{u + 1})
    [Finite (ToType A)] [Finite (ToType B)]
    (eF : F ≅ (ConstSheaf X).obj A) (eG : G ≅ (ConstSheaf X).obj B)
    (k : (finiteConstantMorphismRefinement φ A B eF eG).I₀) :
    (smallEtalePullback
        ((finiteConstantMorphismRefinement φ A B eF eG).f k)).map
          (presentedConstantMorphism φ A B eF eG) ≫
        (smallEtalePullbackConstantIso
          ((finiteConstantMorphismRefinement φ A B eF eG).f k)).hom.app B =
      (smallEtalePullbackConstantIso
          ((finiteConstantMorphismRefinement φ A B eF eG).f k)).hom.app A ≫
        (ConstSheaf
          ((finiteConstantMorphismRefinement φ A B eF eG).X k)).map
          (finiteConstantMorphismRefinement_hom φ A B eF eG k) := by
  let f := presentedConstantMorphism φ A B eF eG
  let D := constantMorphismFirstStage A B f
  let E := constantMorphismSecondStage D k.1
  letI := D.over
  letI := E.over
  let V : SmallEtaleSite X :=
    (E.cover.X k.2).asOverProp X (E.etaleOver k.2)
  have hmap : V.hom =
      (finiteConstantMorphismRefinement φ A B eF eG).f k := by
    have hbind : (finiteConstantMorphismRefinement φ A B eF eG).f k =
        E.cover.f k.2 ≫ D.cover.f k.1 := by
      rfl
    exact (final_structure_morphism_eq D k.1 E k.2).trans hbind.symm
  rw [← hmap]
  change (smallEtalePullback V.hom).map f ≫
      (smallEtalePullbackConstantIso V.hom).hom.app B =
    (smallEtalePullbackConstantIso V.hom).hom.app A ≫
      (ConstSheaf V.left).map (localizedCoefficientHom D k.1 E k.2)
  exact final_pullback_morphism D k.1 E k.2

end FiniteFields.Etale


