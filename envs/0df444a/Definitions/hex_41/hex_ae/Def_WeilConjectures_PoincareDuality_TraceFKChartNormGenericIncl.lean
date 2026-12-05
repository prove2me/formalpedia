-- Prove2me | Definitions.hex_41.hex_ae.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericIncl
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGenericIncl
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:12.07925+00:00
-- url     : https://prove2.me/theorems/41ae2b94-134b-529b-ba49-5f8c00009720
-- title:
--   The generic norm extends the norm on units
-- statement:
--   The norm on rational functions restricts on $f_*\mathbb G_m$ to the norm on units.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_77.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericInclSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic norm extends the norm on units -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartAffineEtale_hom_ext {Y : Scheme.{0}} {A B : SmallEtaleAbelianSheaf Y}
    {α β : A ⟶ B}
    (h : ∀ (W : Y.AffineEtale)
      (z : ToType (A.obj.obj (op ((Scheme.AffineEtale.Spec Y).obj W)))),
      α.hom.app (op ((Scheme.AffineEtale.Spec Y).obj W)) z =
        β.hom.app (op ((Scheme.AffineEtale.Spec Y).obj W)) z) :
    α = β := by
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom
    (G := Scheme.AffineEtale.Spec Y) (ℱ' := B)).symm.injective
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  exact h W.unop z

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [Flat f] [IsLocallyNoetherian Y]
  [IsFinite (Spec.map (chartFunctionFieldMap f))]
  [Flat (Spec.map (chartFunctionFieldMap f))]

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormGeneric_incl :
    (smallEtalePushforward f).map (incl X) ≫ chartNormGeneric f =
      chartNormGm f ≫ incl Y := by
  apply chartAffineEtale_hom_ext
  intro W z
  let V := (Scheme.AffineEtale.Spec Y).obj W
  have : IsAffine V.left := inferInstanceAs (IsAffine (Spec _))
  exact chartNormGenericIncl_affine f V z

end WeilConjectures.PoincareDuality.TraceFK


