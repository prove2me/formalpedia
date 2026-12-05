-- Prove2me | Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:20.403862+00:00
-- url     : https://prove2.me/theorems/4b780cb5-ff00-51ab-8b30-3eb929c3c6e3
-- title:
--   The trace value on a chart of a curve
-- statement:
--   `chartCurveTraceValue`: the value of the trace on $H^2$ of a chart, for a finite flat cover of curves.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero
import Definitions.hex_f7.hex_3d.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericCover
import Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents
import Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare
import Definitions.hex_41.hex_ae.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericIncl
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace value on a chart of a curve -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace value on `H²` of a chart of a finite flat cover of curves. -/
def chartCurveTraceValue {k : Type} [Field k] [IsAlgClosed k]
    {U P Y : Scheme.{0}} [IsIntegral Y] (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek j).obj (constZN U n)).H 2) : ZMod n := by
  let A := ZN n
  let G := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))
  let a := (shriek j).map (constIso (j ≫ p) A).inv
  exact HigherDirectImage.Curve.H2muEquivZMod cY n hn
    (Sheaf.H.map (phi cY n hζ) 2
      (Sheaf.H.map ((supportedTrace j p).app (const Y A)) 2
        ((HFiniteEquiv p G 2).symm (Sheaf.H.map a 2 z))))

end WeilConjectures.PoincareDuality.TraceFK


