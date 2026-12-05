-- Prove2me | Definitions.hex_c6.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKChartNormEtaleBaseChange
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormEtaleBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:59:49.934844+00:00
-- url     : https://prove2.me/theorems/c64b1cd5-abbd-5b38-9af5-bcafb595e938
-- title:
--   The norm commutes with étale base change
-- statement:
--   In a pullback square, the norm of $f$ commutes with base change along étale maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_bc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAnyAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm commutes with étale base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v) (V : Y.Etale)

set_option backward.isDefEq.respectTransparency.types false in

/-- The comparison map of base changes in a pullback square. -/
def chartNormBaseChangeMap :
    ((smallEtaleBaseChange g).obj ((smallEtaleBaseChange v).obj V)).left ⟶
      ((smallEtaleBaseChange f).obj V).left := by
  let b : pullback V.hom v ⟶ Y' := pullback.snd V.hom v
  let r := pullback.fst b g
  let s := pullback.snd b g
  refine pullback.lift (r ≫ pullback.fst V.hom v) (s ≫ u) ?_
  calc
    (r ≫ pullback.fst V.hom v) ≫ V.hom = r ≫ b ≫ v := by
      rw [Category.assoc, pullback.condition]
    _ = s ≫ g ≫ v := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ v) pullback.condition).trans (Category.assoc _ _ _))
    _ = (s ≫ u) ≫ f :=
      (congrArg (s ≫ ·) h.w.symm).trans (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormBaseChangeMap_isPullback :
    IsPullback (chartNormBaseChangeMap h V)
      (pullback.fst ((smallEtaleBaseChange v).obj V).hom g)
      (pullback.fst V.hom f) (pullback.fst V.hom v) := by
  let b : pullback V.hom v ⟶ Y' := pullback.snd V.hom v
  let q := chartNormBaseChangeMap h V
  let w := pullback.fst V.hom v
  let H := (IsPullback.of_hasPullback b g).flip.paste_horiz h
  have hq₁ : q ≫ pullback.fst V.hom f = pullback.fst b g ≫ w :=
    pullback.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd V.hom f = pullback.snd b g ≫ u :=
    pullback.lift_snd _ _ _
  have hw : w ≫ V.hom = b ≫ v := pullback.condition
  have h' : IsPullback (q ≫ pullback.snd V.hom f) (pullback.fst b g) f (w ≫ V.hom) :=
    hq₂.symm ▸ hw.symm ▸ H
  exact IsPullback.of_right h' hq₁ (IsPullback.of_hasPullback V.hom f).flip

variable [IsFinite f] [Flat f] [IsLocallyNoetherian Y]
  [IsFinite g] [Flat g] [IsLocallyNoetherian Y']

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormOver_baseChange [IsAffine V.left]
    [IsAffine ((smallEtaleBaseChange v).obj V).left]
    (z : Γ(((smallEtaleBaseChange f).obj V).left, ⊤)) :
    chartNormOver g ((smallEtaleBaseChange v).obj V) ((chartNormBaseChangeMap h V).appTop z) =
      (pullback.fst V.hom v).appTop (chartNormOver f V z) := by
  let W := (smallEtaleBaseChange v).obj V
  let p : ((smallEtaleBaseChange f).obj V).left ⟶ V.left := pullback.fst V.hom f
  let p' : ((smallEtaleBaseChange g).obj W).left ⟶ W.left := pullback.fst W.hom g
  let q : W.left ⟶ V.left := pullback.fst V.hom v
  have : IsFinite p := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (IsPullback.of_hasPullback V.hom f).flip ‹IsFinite f›
  have : IsFinite p' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (IsPullback.of_hasPullback W.hom g).flip ‹IsFinite g›
  have : Flat p := Flat.isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback V.hom f).flip ‹Flat f›
  have : Flat p' := Flat.isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback W.hom g).flip ‹Flat g›
  have : IsAffine ((smallEtaleBaseChange f).obj V).left := isAffine_of_isAffineHom p
  have : IsAffine ((smallEtaleBaseChange g).obj W).left := isAffine_of_isAffineHom p'
  have : Etale V.hom := V.prop
  have : Etale W.hom := W.prop
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (Y := Y) V.hom
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian (Y := Y') W.hom
  exact chartAffineNorm_baseChange p q p'
    (chartNormBaseChangeMap h V) (chartNormBaseChangeMap_isPullback h V) z

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormGm_baseChange_units [IsAffine V.left]
    [IsAffine ((smallEtaleBaseChange v).obj V).left]
    (z : ToType (((smallEtalePushforward f).obj (Gm X)).obj.obj (op V))) :
    let W := (smallEtaleBaseChange v).obj V
    let z' : ToType ((Gm X').obj.obj (op ((smallEtaleBaseChange g).obj W))) :=
      Gm.mk X' (Units.map (chartNormBaseChangeMap h V).appTop.hom.toMonoidHom (Gm.unit X z))
    (Gm.unit Y' ((chartNormGm g).hom.app (op W) z')).val =
      (pullback.fst V.hom v).appTop (Gm.unit Y ((chartNormGm f).hom.app (op V) z)).val := by
  let W := (smallEtaleBaseChange v).obj V
  let z' : ToType ((Gm X').obj.obj (op ((smallEtaleBaseChange g).obj W))) :=
    Gm.mk X' (Units.map (chartNormBaseChangeMap h V).appTop.hom.toMonoidHom (Gm.unit X z))
  change (Gm.unit Y' ((chartNormGm g).hom.app (op W) z')).val =
    (pullback.fst V.hom v).appTop (Gm.unit Y ((chartNormGm f).hom.app (op V) z)).val
  rw [chartNormGm_app_of_isAffine, chartNormGm_app_of_isAffine,
    chartNormGmApp_unit, chartNormGmApp_unit]
  exact chartNormOver_baseChange h V (Gm.unit X z).val

end WeilConjectures.PoincareDuality.TraceFK


