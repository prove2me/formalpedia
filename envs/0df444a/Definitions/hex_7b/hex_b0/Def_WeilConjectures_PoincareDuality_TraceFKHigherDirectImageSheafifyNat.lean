-- Prove2me | Definitions.hex_7b.hex_b0.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageSheafifyNat
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherDirectImageSheafifyNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:48.620491+00:00
-- url     : https://prove2.me/theorems/7bb0d564-6fe2-5904-b9e1-f8dcb719174a
-- title:
--   Naturality of the sheafified description
-- statement:
--   The identification of sheafified relative cohomology with homology of a pushed-forward resolution is natural.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_54.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRelHNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the sheafified description -/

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

end WeilConjectures.PoincareDuality.TraceFK


