-- Prove2me | solution 1 for WeilConjectures.Etale.ChartData.psi_snd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:38.487172+00:00
-- url     : https://prove2.me/submissions/36c4f548-9dcf-4ee9-8208-2e513d9db358

import Mathlib
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ChartData.psi_snd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0}) [IsIntegral X]

attribute [instance] ChartData.ne ChartData.dom ChartData.ded

namespace ChartData

variable {X} (d : ChartData X)

attribute [local instance] WeilConjectures.Etale.ChartData.alg

attribute [local instance] WeilConjectures.Curve.rightAlg

variable {Ω : Type} [Field Ω]

/-- The generic fibre of a chart receives the function field -/
theorem _root_.solution (f : X.functionField) :
    d.ψ ((pullback.snd d.obj.hom (genericMap X)).appTop
      ((Scheme.ΓSpecIso X.functionField).inv f)) = algebraMap X.functionField d.L f := by
  have h1 : ∀ y, (chartFibreIso d.hU d.φ d.hφ).inv.appTop
      ((pullback.snd d.obj.hom (genericMap X)).appTop y) =
        (Spec.map (CommRingCat.ofHom (algebraMap X.functionField d.L))).appTop y := fun y ↦ by
    rw [← chartFibreIso_inv_snd d.hU d.φ d.hφ]
    exact (congrArg (fun φ ↦ φ.hom y)
      (Scheme.Hom.comp_appTop (chartFibreIso d.hU d.φ d.hφ).inv
        (pullback.snd d.obj.hom (genericMap X)))).symm
  change (Scheme.ΓSpecIso (CommRingCat.of d.L)).hom ((chartFibreIso d.hU d.φ d.hφ).inv.appTop
    ((pullback.snd d.obj.hom (genericMap X)).appTop ((Scheme.ΓSpecIso X.functionField).inv f))) = _
  rw [h1, appTop_SpecMap_apply, Iso.inv_hom_id_apply]
  erw [Iso.inv_hom_id_apply]
  rfl

end ChartData

end WeilConjectures.Etale
end

end
