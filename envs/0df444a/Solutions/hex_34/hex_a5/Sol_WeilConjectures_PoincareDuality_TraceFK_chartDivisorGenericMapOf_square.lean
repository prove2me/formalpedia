-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartDivisorGenericMapOf_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:39:36.143654+00:00
-- url     : https://prove2.me/submissions/9969e560-eb0a-4231-b254-09d2344ca230

import Mathlib
import Definitions.hex_37.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericAbstract

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartDivisorGenericMapOf_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.chartNormSquareRestriction_pullback from Definitions.hex_26.hex_70.Def_WeilConjectures_PoincareDuality_TraceFKChartNormSquareIso

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartNormSquareRestriction_pullback from Definitions.hex_26.hex_70.Def_WeilConjectures_PoincareDuality_TraceFKChartNormSquareIso

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v) (V : Y.Etale)

set_option backward.isDefEq.respectTransparency.types false in
theorem chartNormSquareRestrictionIso_hom :
    (chartNormSquareRestrictionIso h V).hom = (chartNormSquareRestriction h V).left := by
  apply pullback.hom_ext
  · exact (IsPullback.isoPullback_hom_fst (chartNormSquareRestriction_pullback h V)).trans
      (pullback.lift_fst _ _ _).symm
  · exact (IsPullback.isoPullback_hom_snd (chartNormSquareRestriction_pullback h V)).trans
      (pullback.lift_snd _ _ _).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

section Square

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v)
  (V : Y.Etale) {D : X.Etale} (e : D ⟶ (smallEtaleBaseChange f).obj V)

set_option backward.isDefEq.respectTransparency.types false in
/-- The generic fibre square commutes -/
theorem _root_.solution :
    chartDivisorGenericMapOf h V e ≫ pullback.fst V.hom v =
      pullback.fst D.hom u ≫ e.left ≫ pullback.fst V.hom f := by
  let w := chartNormSquareRestrictionIso h V
  let p := pullback.fst ((smallEtaleBaseChange f).obj V).hom u
  let r := pullback.fst ((smallEtaleBaseChange v).obj V).hom g
  let s := pullback.fst V.hom v
  let t := pullback.fst V.hom f
  let b := ((smallEtaleBaseChange u).map e).left
  have h₁ : w.hom ≫ p = chartNormBaseChangeMap h V :=
    (congrArg (· ≫ p) (chartNormSquareRestrictionIso_hom h V)).trans
      (pullback.lift_fst _ _ _)
  have h₂ : chartNormBaseChangeMap h V ≫ t = r ≫ s :=
    (chartNormBaseChangeMap_isPullback h V).w
  have h₃ : w.inv ≫ r ≫ s = p ≫ t := by
    have hh : w.hom ≫ p ≫ t = r ≫ s :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) h₁).trans h₂)
    exact (congrArg (w.inv ≫ ·) hh).symm.trans (Iso.inv_hom_id_assoc _ _)
  change ((b ≫ w.inv) ≫ r) ≫ s = _
  calc
    _ = b ≫ w.inv ≫ r ≫ s := by simp only [Category.assoc]
    _ = b ≫ p ≫ t := congrArg (b ≫ ·) h₃
    _ = _ := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))

end Square

end WeilConjectures.PoincareDuality.TraceFK
end

end
