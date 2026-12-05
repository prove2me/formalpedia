-- Prove2me | Definitions.hex_98.hex_a3.Def_WeilConjectures_PoincareDuality_TraceFKChartIntegralAffine
-- name    : WeilConjectures_PoincareDuality_TraceFKChartIntegralAffine
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:18.029026+00:00
-- url     : https://prove2.me/theorems/98a38399-f2c3-5621-a591-832203155dc5
-- title:
--   Integral affine étale objects as charts
-- statement:
--   `chartOfIntegralAffine`: an integral affine étale object of a curve, as a chart.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Integral affine étale objects as charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (V : X.Etale) [IsAffine V.left] [IsIntegral V.left]
  {U : X.Opens} (hU : IsAffineOpen U) (hV : ⊤ ≤ V.hom ⁻¹ᵁ U)

set_option backward.isDefEq.respectTransparency.types false in

/-- An integral affine étale object, as a chart. -/
def chartOfIntegralAffine : ChartData X := by
  letI : IsAffine ((𝟭 Scheme).obj V.left) := inferInstanceAs (IsAffine V.left)
  let φ := V.hom.appLE U ⊤ hV
  have hφ : φ.hom.Etale :=
    HasRingHomProperty.appLE (P := @Etale) V.hom V.prop
      ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ hV
  letI : Nonempty U := (inferInstance : Nonempty V.left).map fun v ↦
    ⟨V.hom v, hV (show v ∈ (⊤ : V.left.Opens) from trivial)⟩
  letI : Algebra Γ(X, U) Γ(V.left, ⊤) := φ.hom.toAlgebra
  have : Algebra.Etale Γ(X, U) Γ(V.left, ⊤) := hφ
  have := isDedekindDomain_affine c hU
  exact ⟨U, hU, inferInstance, Γ(V.left, ⊤), φ, hφ, inferInstance,
    WeilConjectures.Curve.isDedekindDomain_of_etale' (A := Γ(X, U))⟩

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart of an integral affine étale object is that object. -/
def chartOfIntegralAffineIso : (chartOfIntegralAffine c V hU hV).obj ≅ V := by
  letI : IsAffine ((𝟭 Scheme).obj V.left) := inferInstanceAs (IsAffine V.left)
  refine MorphismProperty.Over.isoMk V.left.isoSpec.symm ?_
  change V.left.isoSpec.inv ≫ V.hom = Spec.map (V.hom.appLE U ⊤ hV) ≫ hU.fromSpec
  have h := IsAffineOpen.SpecMap_appLE_fromSpec V.hom hU (isAffineOpen_top V.left) hV
  rw [IsAffineOpen.fromSpec_top] at h
  exact h.symm

end WeilConjectures.PoincareDuality.TraceFK


