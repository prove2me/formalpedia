-- Prove2me | Definitions.hex_e2.hex_0a.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorCoverMaps
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorCoverMaps
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:20.267251+00:00
-- url     : https://prove2.me/theorems/e20a05a9-e642-5cfa-a4c6-535fe482d63f
-- title:
--   Components of the preimage of a chart
-- statement:
--   The inclusion of a component and its map to the chart, finite (and flat if $f$ is), over $k$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_cb.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorCover
import Definitions.hex_0e.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFunctionFieldFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Components of the preimage of a chart -/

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

local notation "D" => chartDivisorCoverData f cX d i
local notation "W" => chartDivisorCover f d

set_option backward.isDefEq.respectTransparency.types false in

/-- The inclusion of a component in the preimage. -/
def chartDivisorCoverInclusion : (D).obj ⟶ W :=
  (chartDivisorCoverDataIso f cX d i).hom ≫
    MorphismProperty.Over.homMk (componentOpen i).ι rfl trivial

set_option backward.isDefEq.respectTransparency.types false in

/-- The map from a component to the chart. -/
def chartDivisorCoverMap : Spec (D).B ⟶ Spec d.B :=
  (chartDivisorCoverInclusion f cX d i).left ≫ chartDivisorProjection f d

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartDivisorCoverMap_eq :
    chartDivisorCoverMap f cX d i =
      (chartDivisorCoverDataIso f cX d i).hom.left ≫
        (componentOpen i).ι ≫ chartDivisorProjection f d :=
  Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- The map from a component to the chart is finite. Registered as an instance. -/
instance chartDivisorCoverMap_finite : IsFinite (chartDivisorCoverMap f cX d i) := by
  have : IsFinite (componentOpen i).ι := chartComponent_finite i
  let e := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso (chartDivisorCoverDataIso f cX d i)
  rw [chartDivisorCoverMap_eq]
  exact MorphismProperty.comp_mem (@IsFinite) e.hom _ (MorphismProperty.of_isIso @IsFinite e.hom)
    (MorphismProperty.comp_mem (@IsFinite) (componentOpen i).ι (chartDivisorProjection f d)
      (chartComponent_finite i) (chartDivisorProjection_finite f d))

set_option backward.isDefEq.respectTransparency.types false in
/-- It is flat if `f` is. Registered as an instance. -/
instance chartDivisorCoverMap_flat [Flat f] : Flat (chartDivisorCoverMap f cX d i) := by
  let e := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso (chartDivisorCoverDataIso f cX d i)
  have hOpen : Flat (componentOpen i).ι := inferInstance
  rw [chartDivisorCoverMap_eq]
  exact MorphismProperty.comp_mem (@Flat) e.hom _ (MorphismProperty.of_isIso @Flat e.hom)
    (MorphismProperty.comp_mem (@Flat) (componentOpen i).ι (chartDivisorProjection f d)
      hOpen (chartDivisorProjection_flat f d))

set_option backward.isDefEq.respectTransparency.types false in
theorem chartDivisorCoverMap_over (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX) :
    chartDivisorCoverMap f cX d i ≫ d.obj.hom ≫ cY = (D).obj.hom ≫ cX := by
  let e := chartDivisorCoverInclusion f cX d i
  have hp : chartDivisorProjection f d ≫ d.obj.hom = (W).hom ≫ f := pullback.condition
  calc
    _ = e.left ≫ ((chartDivisorProjection f d ≫ d.obj.hom) ≫ cY) :=
      (Category.assoc _ _ _).trans (congrArg (e.left ≫ ·) (Category.assoc _ _ _).symm)
    _ = e.left ≫ ((W).hom ≫ cX) :=
      congrArg (e.left ≫ ·) ((congrArg (· ≫ cY) hp).trans
        ((Category.assoc _ _ _).trans (congrArg ((W).hom ≫ ·) hf)))
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cX) e.w)

end WeilConjectures.PoincareDuality.TraceFK


