-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormMu_app_affine_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:48.172462+00:00
-- url     : https://prove2.me/submissions/0339162c-a9b7-4b38-8c8c-630e297904f0

import Mathlib
import Definitions.hex_6e.hex_b0.Def_WeilConjectures_PoincareDuality_TraceFKChartNormKummer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormMu_app_affine_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The norm on μ_n over affine étale objects -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [IsLocallyNoetherian Y] (n : ℕ) (V : Y.AffineEtale) :
    let U := (Scheme.AffineEtale.Spec Y).obj V
    let U' := (smallEtaleBaseChange f).obj U
    let _ : IsAffine U.left := inferInstanceAs (IsAffine (Spec _))
    ∀ z : ToType ((mu X n).obj.obj (op U')),
      (Gm.unit Y ((kernel.ι (n • 𝟙 (Gm Y))).hom.app (op U)
        ((chartNormMu f n).hom.app (op U) z))).val =
        chartNormOver f U (Gm.unit X ((kernel.ι (n • 𝟙 (Gm X))).hom.app (op U') z)).val := by
  intro U U' _ z
  let P := smallEtalePushforward f
  let ix := kernel.ι (n • 𝟙 (Gm X))
  let iy := kernel.ι (n • 𝟙 (Gm Y))
  have h : chartNormMu f n ≫ iy = P.map ix ≫ chartNormGm f := kernel.lift_ι _ _ _
  have e := congrArg (fun k : P.obj (mu X n) ⟶ Gm Y ↦ k.hom.app (op U) z) h
  change iy.hom.app (op U) ((chartNormMu f n).hom.app (op U) z) =
    (chartNormGm f).hom.app (op U) (ix.hom.app (op U') z) at e
  have hn : (chartNormGm f).hom.app (op U) = chartNormGmApp f U := chartNormGm_app_affine f V
  rw [hn] at e
  exact (congrArg (fun u ↦ (Gm.unit Y u).val) e).trans
    (chartNormGmApp_unit f U (ix.hom.app (op U') z))

end WeilConjectures.PoincareDuality.TraceFK
end

end
