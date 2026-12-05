-- Prove2me | Definitions.hex_7f.hex_9f.Def_WeilConjectures_PoincareDuality_FundSuccLerayNat
-- name    : WeilConjectures_PoincareDuality_FundSuccLerayNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:22:44.237842+00:00
-- url     : https://prove2.me/theorems/7f9f6d7c-24cc-5d1b-9f65-12ff5ffed6cd
-- title:
--   Naturality of higher direct images computed by resolutions
-- statement:
--   The identification of $R^{n+1}f_*$ with the homology of a pushed-forward resolution is natural in the sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of higher direct images computed by resolutions -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.FundSucc.LerayNat

universe u

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)

local notation "C₀" => pushCx J' Φ R
local notation "C₁" => pushCx J' Φ R'
/-- The map of pushed-forward resolutions induced by a map of resolutions. -/
private abbrev pushedResolutionMap :
    C₀ ⟶ C₁ :=
  ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).mapHomologicalComplex
    (ComplexShape.up ℕ)).map φ.hom

local notation "pφ" => pushedResolutionMap J' Φ φ

set_option backward.isDefEq.respectTransparency.types false in

lemma cocycleClass_postcomp {U : C'}
    (c : freeSheaf J ((Φ).obj U) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    (HomologicalComplex.homologyMap pφ (n + 1)).hom.app (op U) (cocycleClass J' Φ R n c hc) =
      cocycleClass J' Φ R' n (c ≫ φ.hom.f (n + 1)) (by simp [reassoc_of% hc]) := by
  let z := trFree J' Φ U _ c
  let z' := trFree J' Φ U _ (c ≫ φ.hom.f (n + 1))
  have hz : z ≫ (C₀).d (n + 1) (n + 2) = 0 := trFree_comp_d J' Φ R n hc
  have hz' : z' ≫ (C₁).d (n + 1) (n + 2) = 0 :=
    trFree_comp_d J' Φ R' n (by simp [reassoc_of% hc])
  have hMap : z ≫ (pφ).f (n + 1) = z' := (trFree_comp J' Φ c (φ.hom.f (n + 1))).symm
  have hCycles : (C₀).liftCycles z (n + 2) (by simp) hz ≫
      HomologicalComplex.cyclesMap pφ (n + 1) = (C₁).liftCycles z' (n + 2) (by simp) hz' := by
    rw [← cancel_mono ((C₁).iCycles (n + 1)), Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
      HomologicalComplex.liftCycles_i]
    exact hMap
  change (HomologicalComplex.homologyMap pφ (n + 1)).hom.app (op U)
    (homFreeSheafEquiv J' U _ ((C₀).liftCycles z (n + 2) (by simp) hz ≫ (C₀).homologyπ (n + 1))) =
      homFreeSheafEquiv J' U _ ((C₁).liftCycles z' (n + 2) (by simp) hz' ≫ (C₁).homologyπ (n + 1))
  rw [← homFreeSheafEquiv_comp, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, hCycles]

end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)

local notation "C₀" => pushCx J' Φ R
local notation "C₁" => pushCx J' Φ R'
/-- The comparison map of pushed-forward resolutions, first form. -/
private abbrev pushedComparisonMap₁ :
    C₀ ⟶ C₁ :=
  ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).mapHomologicalComplex
    (ComplexShape.up ℕ)).map φ.hom

local notation "pφ" => pushedComparisonMap₁ J' Φ φ

set_option backward.isDefEq.respectTransparency.types false in

lemma relHToHomology_postcomp :
    (relH J Φ (n + 1)).map α ≫ relHToHomology J' Φ R' n =
      relHToHomology J' Φ R n ≫ (HomologicalComplex.homologyMap pφ (n + 1)).hom := by
  ext U x
  change (relHToHomology J' Φ R' n).app U (((relH J Φ (n + 1)).map α).app U x) =
    (HomologicalComplex.homologyMap pφ (n + 1)).hom.app U ((relHToHomology J' Φ R n).app U x)
  obtain ⟨c, hc, rfl⟩ := R.extMk_surjective x (n + 2) rfl
  rw [relH_map_app_apply, InjectiveResolution.extMk_comp_mk₀ c (n + 2) rfl hc φ,
    relHToHomology_app_apply, relHToHomology_app_apply, extToHomology_extMk, extToHomology_extMk]
  exact (cocycleClass_postcomp J' Φ φ n c hc).symm

end Site

section Site

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {J : GrothendieckTopology C} [HasSheafify J Ab.{u + 1}]
  (J' : GrothendieckTopology C') [HasSheafify J' Ab.{u + 1}]
  (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {G G' : Sheaf J Ab.{u + 1}} {α : G ⟶ G'}
  {R : InjectiveResolution G} {R' : InjectiveResolution G'}
  (φ : InjectiveResolution.Hom R R' α) (n : ℕ)

local notation "C₀" => pushCx J' Φ R
local notation "C₁" => pushCx J' Φ R'
/-- The comparison map of pushed-forward resolutions. -/
private abbrev pushedComparisonMap :
    C₀ ⟶ C₁ :=
  ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).mapHomologicalComplex
    (ComplexShape.up ℕ)).map φ.hom

local notation "pφ" => pushedComparisonMap J' Φ φ

set_option backward.isDefEq.respectTransparency.types false in

lemma sheafifyRelHIsoHomology_naturality :
    (relH J Φ (n + 1) ⋙ presheafToSheaf J' Ab.{u + 1}).map α ≫
        (sheafifyRelHIsoHomology J' Φ R' n).hom =
      (sheafifyRelHIsoHomology J' Φ R n).hom ≫ HomologicalComplex.homologyMap pφ (n + 1) := by
  let a := sheafificationAdjunction J' Ab.{u + 1}
  let P := (relH J Φ (n + 1)).obj G
  let P' := (relH J Φ (n + 1)).obj G'
  apply (a.homEquiv P ((C₁).homology (n + 1))).injective
  change (a.homEquiv P ((C₁).homology (n + 1))) ((presheafToSheaf J' Ab.{u + 1}).map ((relH J Φ (n + 1)).map α) ≫
    (a.homEquiv P' ((C₁).homology (n + 1))).symm (relHToHomology J' Φ R' n)) =
      (a.homEquiv P ((C₁).homology (n + 1)))
        ((a.homEquiv P ((C₀).homology (n + 1))).symm (relHToHomology J' Φ R n) ≫
          HomologicalComplex.homologyMap pφ (n + 1))
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact relHToHomology_postcomp J' Φ φ n

end Site

lemma higherDirectImageIsoHomology_naturality {X Y : Scheme.{0}} (f : X ⟶ Y)
    {G G' : SmallEtaleAbelianSheaf X} {α : G ⟶ G'}
    {R : InjectiveResolution G} {R' : InjectiveResolution G'}
    (φ : InjectiveResolution.Hom R R' α) (n : ℕ) :
    (higherDirectImage f (n + 1)).map α ≫ (higherDirectImageIsoHomology f R' n).hom =
      (higherDirectImageIsoHomology f R n).hom ≫ HomologicalComplex.homologyMap
        (((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)
        (n + 1) :=
  sheafifyRelHIsoHomology_naturality (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) φ n

section Push

open WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

variable {D Y X : Scheme.{0}} (i : D ⟶ Y) [IsFinite i] (f : Y ⟶ X)

/-- The map induced on cokernels. -/
def descHom {Z : Type*} [Category* Z] [Abelian Z] [EnoughInjectives Z] {G G' : Z} (α : G ⟶ G') :
    InjectiveResolution.Hom (injectiveResolution G) (injectiveResolution G') α :=
  ⟨InjectiveResolution.desc α (injectiveResolution G') (injectiveResolution G), by
    rw [InjectiveResolution.desc_commutes_zero]
    simp⟩

end Push

section Comp

open WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

variable {Y X W : Scheme.{0}} (f : Y ⟶ X) (g : X ⟶ W) [IsFinite g]

lemma homologyMapExactIso_naturality {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {K K' : CochainComplex C ℕ}
    (φ : K ⟶ K') (n : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) n ≫
        (homologyMapExactIso F K' n).hom =
      (homologyMapExactIso F K n).hom ≫ F.map (HomologicalComplex.homologyMap φ n) :=
  ShortComplex.mapHomologyIso_hom_naturality ((HomologicalComplex.shortComplexFunctor C _ n).map φ) F

end Comp

end WeilConjectures.PoincareDuality.FundSucc.LerayNat


