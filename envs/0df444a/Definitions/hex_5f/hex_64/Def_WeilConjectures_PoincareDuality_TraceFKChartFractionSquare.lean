-- Prove2me | Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare
-- name    : WeilConjectures_PoincareDuality_TraceFKChartFractionSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:47.395591+00:00
-- url     : https://prove2.me/theorems/5f64d048-b589-5a34-a6ec-23916693b553
-- title:
--   Function fields of affine charts
-- statement:
--   `chartFractionSections`: the generic fibre of an affine integral chart has ring of functions its fraction field; `chartFractionMap`: the map of fraction fields induced by a map of charts.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Function fields of affine charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (dX : ChartData X) (dY : ChartData Y)

attribute [local instance] ChartData.alg Curve.rightAlg

/-- Functions on the generic fibre of a chart form its fraction field. -/
def chartFractionSections {Z : Scheme.{0}} [IsIntegral Z] (d : ChartData Z) :
    Γ(((smallEtaleBaseChange (genericMap Z)).obj d.obj).left, ⊤) ≃+* d.L :=
  RingEquiv.ofRingHom d.ψ d.ψinv (RingHom.ext d.ψ_ψinv) (RingHom.ext d.ψinv_ψ)

variable
  (a : Spec dX.B ⟶ Spec dY.B)
  (b : ((smallEtaleBaseChange (genericMap X)).obj dX.obj).left ⟶
    ((smallEtaleBaseChange (genericMap Y)).obj dY.obj).left)

/-- The map of fraction fields induced by a map of charts. -/
def chartFractionMap : dY.L →+* dX.L :=
  dX.ψ.comp (b.appTop.hom.comp dY.ψinv)

end WeilConjectures.PoincareDuality.TraceFK


