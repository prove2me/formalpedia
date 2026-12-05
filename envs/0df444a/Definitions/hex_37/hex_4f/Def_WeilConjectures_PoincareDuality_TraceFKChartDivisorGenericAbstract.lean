-- Prove2me | Definitions.hex_37.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericAbstract
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericAbstract
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T03:36:20.908963+00:00
-- url     : https://prove2.me/theorems/374f52c4-66ea-525f-90dc-403460249b25
-- title:
--   Generic fibres of charts, abstractly
-- statement:
--   The inclusion and map of generic fibres induced by a morphism of étale objects in a pullback square.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_26.hex_70.Def_WeilConjectures_PoincareDuality_TraceFKChartNormSquareIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic fibres of charts, abstractly -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartEtaleBaseChangeMap_isPullback {A B : Scheme.{0}} (u : A ⟶ B)
    {D W : B.Etale} (e : D ⟶ W) :
    IsPullback (pullback.fst D.hom u) ((smallEtaleBaseChange u).map e).left
      e.left (pullback.fst W.hom u) := by
  let q := ((smallEtaleBaseChange u).map e).left
  have h₁ : q ≫ pullback.fst W.hom u = pullback.fst D.hom u ≫ e.left :=
    pullback.lift_fst _ _ _
  have h₂ : q ≫ pullback.snd W.hom u = pullback.snd D.hom u :=
    ((smallEtaleBaseChange u).map e).w
  have h := IsPullback.of_hasPullback D.hom u
  have H : IsPullback (pullback.fst D.hom u) (q ≫ pullback.snd W.hom u)
      (e.left ≫ W.hom) u := h₂.symm ▸ e.w.symm ▸ h
  exact H.of_bot h₁.symm (IsPullback.of_hasPullback W.hom u)

set_option backward.isDefEq.respectTransparency.types false in
theorem chartEtaleBaseChangeMap_compIso {A B C : Scheme.{0}} (u : A ⟶ B)
    {D W : B.Etale} (e : D ⟶ W) (E : D.left ≅ C) (j : C ⟶ W.left)
    (hE : E.hom ≫ j = e.left) :
    IsPullback ((smallEtaleBaseChange u).map e).left
      (pullback.fst D.hom u ≫ E.hom) (pullback.fst W.hom u) j := by
  have hp : IsPullback E.hom e.left j (𝟙 W.left) :=
    IsPullback.of_horiz_isIso ⟨hE.trans (Category.comp_id _).symm⟩
  have h := (chartEtaleBaseChangeMap_isPullback u e).paste_horiz hp
  have h' : IsPullback ((smallEtaleBaseChange u).map e).left
      (pullback.fst D.hom u ≫ E.hom) (pullback.fst W.hom u ≫ 𝟙 W.left) j := h.flip
  exact (Category.comp_id (pullback.fst W.hom u)) ▸ h'

section Square

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v)
  (V : Y.Etale) {D : X.Etale} (e : D ⟶ (smallEtaleBaseChange f).obj V)

set_option backward.isDefEq.respectTransparency.types false in
/-- The inclusion of generic fibres induced by a morphism of étale objects. -/
def chartDivisorGenericInclusionOf :
    ((smallEtaleBaseChange u).obj D).left ⟶
      ((smallEtaleBaseChange g).obj ((smallEtaleBaseChange v).obj V)).left :=
  ((smallEtaleBaseChange u).map e).left ≫ (chartNormSquareRestrictionIso h V).inv

set_option backward.isDefEq.respectTransparency.types false in
/-- The induced map of generic fibres. -/
def chartDivisorGenericMapOf :
    ((smallEtaleBaseChange u).obj D).left ⟶ ((smallEtaleBaseChange v).obj V).left :=
  chartDivisorGenericInclusionOf h V e ≫ pullback.fst ((smallEtaleBaseChange v).obj V).hom g

end Square

end WeilConjectures.PoincareDuality.TraceFK


