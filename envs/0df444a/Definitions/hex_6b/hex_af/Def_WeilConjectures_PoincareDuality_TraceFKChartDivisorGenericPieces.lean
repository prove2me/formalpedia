-- Prove2me | Definitions.hex_6b.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericPieces
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericPieces
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:45.773793+00:00
-- url     : https://prove2.me/theorems/6bafaf2f-f849-54f1-a4a6-89a98a2aefd7
-- title:
--   Generic fibres of the components
-- statement:
--   The inclusion and map of the generic fibre of each component.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_0a.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorCoverMaps
import Definitions.hex_37.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericAbstract

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic fibres of the components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents (componentOpen)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (d : ChartData Y)
  (i : _root_.ConnectedComponents (chartDivisorCover f d).left)

local notation "DC" => chartDivisorCoverData f cX d i
local notation "W" => chartDivisorCover f d

set_option backward.isDefEq.respectTransparency.types false in
theorem chartDivisorCoverBaseChange_pullback {T : Scheme.{0}} (u : T ⟶ X) :
    let E := (etaleToScheme X).mapIso (chartDivisorCoverDataIso f cX d i)
    IsPullback ((smallEtaleBaseChange u).map (chartDivisorCoverInclusion f cX d i)).left
      (pullback.fst (DC).obj.hom u ≫ E.hom) (pullback.fst (W).hom u) (componentOpen i).ι := by
  let e := chartDivisorCoverInclusion f cX d i
  let E := (etaleToScheme X).mapIso (chartDivisorCoverDataIso f cX d i)
  exact chartEtaleBaseChangeMap_compIso u e E (componentOpen i).ι rfl

variable [IsDominant f]

set_option backward.isDefEq.respectTransparency.types false in

/-- The inclusion of the generic fibre of a component. -/
def chartDivisorGenericInclusion :=
  chartDivisorGenericInclusionOf (chartGenericMap_isPullback f) d.obj
    (D := (DC).obj) (chartDivisorCoverInclusion f cX d i)

set_option backward.isDefEq.respectTransparency.types false in

/-- The map of the generic fibre of a component. -/
def chartDivisorGenericMap :=
  chartDivisorGenericMapOf (chartGenericMap_isPullback f) d.obj
    (D := (DC).obj) (chartDivisorCoverInclusion f cX d i)

end WeilConjectures.PoincareDuality.TraceFK


