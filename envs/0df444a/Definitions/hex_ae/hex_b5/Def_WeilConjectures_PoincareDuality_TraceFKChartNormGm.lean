-- Prove2me | Definitions.hex_ae.hex_b5.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGm
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:56:56.54927+00:00
-- url     : https://prove2.me/theorems/aeb55ba6-dd4b-5c5e-8a42-77e422b2278b
-- title:
--   The norm on units as a map of sheaves
-- statement:
--   Here $f:X\to Y$ is finite and flat over a locally noetherian $Y$, and the norm of $f$ sends functions on $f^{-1}(V)$ to functions on $V$. `chartNormGm f` $:f_*\mathbb G_{m,X}\to\mathbb G_{m,Y}$, defined on affine étale objects and extended by density.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm on units as a map of sheaves -/

noncomputable section

open AlgebraicGeometry CategoryTheory FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [IsLocallyNoetherian Y]

/-- The sheaf `f_* 𝔾_m`. -/
private abbrev GmPush := (smallEtalePushforward f).obj (Gm X)
/-- The inclusion of affine étale objects. -/
private abbrev affineEtale (Y : Scheme.{0}) := Scheme.AffineEtale.Spec Y

set_option backward.isDefEq.respectTransparency.types false in
/-- The norm on units over affine étale objects. -/
private def normAffineNat :
    (affineEtale Y).op ⋙ (GmPush f).obj ⟶ (affineEtale Y).op ⋙ (Gm Y).obj where
  app V := by
    have : IsAffine ((affineEtale Y).obj V.unop).left := inferInstanceAs (IsAffine (Spec _))
    exact chartNormGmApp f ((affineEtale Y).obj V.unop)
  naturality U V a := by
    have : IsAffine ((affineEtale Y).obj U.unop).left := inferInstanceAs (IsAffine (Spec _))
    have : IsAffine ((affineEtale Y).obj V.unop).left := inferInstanceAs (IsAffine (Spec _))
    exact chartNormGmApp_naturality f ((affineEtale Y).map a.unop)

/-- The norm `f_* 𝔾_{m,X} ⟶ 𝔾_{m,Y}`. -/
def chartNormGm : GmPush f ⟶ Gm Y :=
  ⟨Functor.IsCoverDense.restrictHomEquivHom (G := affineEtale Y) (ℱ' := Gm Y)
    (normAffineNat f)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem chartNormGm_app_affine (V : Y.AffineEtale) :
    let _ : IsAffine ((affineEtale Y).obj V).left := inferInstanceAs (IsAffine (Spec _))
    (chartNormGm f).hom.app (op ((affineEtale Y).obj V)) =
      chartNormGmApp f ((affineEtale Y).obj V) := by
  intro
  have h := (Functor.IsCoverDense.restrictHomEquivHom
    (G := affineEtale Y) (ℱ' := Gm Y)).left_inv (normAffineNat f)
  exact NatTrans.congr_app h (op V)

end WeilConjectures.PoincareDuality.TraceFK


