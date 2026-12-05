-- Prove2me | Definitions.hex_d7.hex_54.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRelHNat
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRelHNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:43.669751+00:00
-- url     : https://prove2.me/theorems/d7540861-fabd-50e4-b7d0-37547996598c
-- title:
--   Naturality of the relative-cohomology description
-- statement:
--   The map from relative cohomology to the homology of a pushed-forward resolution is natural in the resolution.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_42.hex_25.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the relative-cohomology description -/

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

end WeilConjectures.PoincareDuality.TraceFK


