-- Prove2me | Definitions.hex_26.hex_70.Def_WeilConjectures_PoincareDuality_TraceFKChartNormSquareIso
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormSquareIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T03:33:19.724795+00:00
-- url     : https://prove2.me/theorems/26709417-9c7f-58d5-adbe-ef8aae140a36
-- title:
--   Iterated base changes in a square are isomorphic
-- statement:
--   `chartNormSquareRestrictionIso`: in a pullback square, the two iterated base changes of an étale object are isomorphic.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_04.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Iterated base changes in a square are isomorphic -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v) (V : Y.Etale)

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormSquareRestriction_pullback :
    IsPullback (chartNormBaseChangeMap h V)
      (pullback.snd ((smallEtaleBaseChange v).obj V).hom g)
      (pullback.snd V.hom f) u := by
  let b := pullback.snd V.hom v
  let w := pullback.fst V.hom v
  let r := pullback.fst b g
  let s := pullback.snd b g
  let q := chartNormBaseChangeMap h V
  have h₁ : q ≫ pullback.fst V.hom f = r ≫ w := pullback.lift_fst _ _ _
  have h₂ : q ≫ pullback.snd V.hom f = s ≫ u := pullback.lift_snd _ _ _
  have hp : IsPullback (r ≫ w) s V.hom (g ≫ v) :=
    ((IsPullback.of_hasPullback b g).flip.paste_vert
      (IsPullback.of_hasPullback V.hom v).flip).flip
  have hp' : IsPullback (q ≫ pullback.fst V.hom f) s V.hom (u ≫ f) :=
    h₁.symm ▸ h.w.symm ▸ hp
  exact hp'.of_right h₂ (IsPullback.of_hasPullback V.hom f)

set_option backward.isDefEq.respectTransparency.types false in

/-- The two iterated base changes of an étale object in a pullback square are isomorphic. -/
def chartNormSquareRestrictionIso :
    ((smallEtaleBaseChange g).obj ((smallEtaleBaseChange v).obj V)).left ≅
      ((smallEtaleBaseChange u).obj ((smallEtaleBaseChange f).obj V)).left :=
  (chartNormSquareRestriction_pullback h V).isoPullback

end WeilConjectures.PoincareDuality.TraceFK


