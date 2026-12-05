-- Prove2me | Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:38.995067+00:00
-- url     : https://prove2.me/theorems/b731c455-64ce-5e6b-bfea-a0338a41dab2
-- title:
--   Indexing components of the preimage
-- statement:
--   `chartIndex`: the connected components of the preimage of a chart.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_3a.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorCoverFibre
import Definitions.hex_64.hex_23.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibreEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Indexing components of the preimage -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
  (d : ChartData Y)
  (y : (etalePt (kPts cY)).obj d.obj)

/-- The connected components of the preimage of the chart. -/
private abbrev chartIndex := _root_.ConnectedComponents (chartDivisorCover f d).left

end WeilConjectures.PoincareDuality.TraceFK


