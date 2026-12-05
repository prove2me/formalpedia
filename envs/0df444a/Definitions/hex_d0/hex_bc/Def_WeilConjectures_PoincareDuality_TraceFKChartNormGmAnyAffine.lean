-- Prove2me | Definitions.hex_d0.hex_bc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAnyAffine
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGmAnyAffine
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:58:12.876567+00:00
-- url     : https://prove2.me/theorems/d0bcbb1c-0953-50c7-8baa-570d6adf6164
-- title:
--   The norm on units over any affine étale object
-- statement:
--   `chartNormGm f` over an affine étale $V$ is `chartNormGmApp f V`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_b5.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm on units over any affine étale object -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [IsLocallyNoetherian Y]

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormGm_app_of_isAffine (V : Y.Etale) [IsAffine V.left] :
    (chartNormGm f).hom.app (op V) = chartNormGmApp f V := by
  let i := V.left.isoSpec
  let a : Spec Γ(V.left, ⊤) ⟶ Y := i.inv ≫ V.hom
  have : Etale V.hom := V.prop
  have : Etale a := inferInstanceAs (Etale (i.inv ≫ V.hom))
  let U := Scheme.AffineEtale.mk a
  let W := (Scheme.AffineEtale.Spec Y).obj U
  let e : W ≅ V := MorphismProperty.Over.isoMk i.symm rfl
  have : IsAffine W.left := inferInstanceAs (IsAffine (Spec _))
  let g := e.hom.op
  let P := ((smallEtalePushforward f).obj (Gm X)).obj
  let Q := (Gm Y).obj
  apply (cancel_mono (Q.map g)).1
  exact ((chartNormGm f).hom.naturality g).symm.trans
    ((congrArg (fun k ↦ P.map g ≫ k) (chartNormGm_app_affine f U)).trans
      (chartNormGmApp_naturality f e.hom))

end WeilConjectures.PoincareDuality.TraceFK


