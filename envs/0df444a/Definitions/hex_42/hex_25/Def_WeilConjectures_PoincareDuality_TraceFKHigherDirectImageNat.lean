-- Prove2me | Definitions.hex_42.hex_25.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageNat
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherDirectImageNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:48.341339+00:00
-- url     : https://prove2.me/theorems/4225290b-2f57-52f3-a30c-8bcf3c8c2d10
-- title:
--   Naturality of higher direct images computed by cocycles
-- statement:
--   The class of a cocycle in the injective resolution used to compute $R^nf_*$ is compatible with postcomposition by a map of sheaves (`cocycleClass_postcomp`).
-- source:
--   SGA 4, Exp. XVII, 5.1.2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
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
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_05.hex_93.Def_WeilConjectures_Etale_HigherDirectImageDerived
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of higher direct images computed by cocycles -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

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

end WeilConjectures.PoincareDuality.TraceFK


