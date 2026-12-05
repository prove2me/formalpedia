-- Prove2me | Definitions.hex_4b.hex_cb.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorCover
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorCover
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:46.095092+00:00
-- url     : https://prove2.me/theorems/4bcb725c-c8d0-5216-aa0b-4a30c47d29fb
-- title:
--   The preimage of a chart and its components
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$; `Dq c` is the sheaf of divisors on the $k$-points, and `d` an affine integral chart of $Y$. `chartDivisorCover f d`: the preimage of $d$, finite (and flat if $f$ is) over it; its connected components are affine integral charts of $X$ (`chartDivisorCoverData`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_a5.Def_WeilConjectures_PoincareDuality_TraceFKChartComponentGeometry
import Definitions.hex_13.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibre
import Definitions.hex_ce.hex_b4.Def_WeilConjectures_PoincareDuality_TraceFKChartEtaleIntegralStalks
import Definitions.hex_98.hex_a3.Def_WeilConjectures_PoincareDuality_TraceFKChartIntegralAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The preimage of a chart and its components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents (componentOpen)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (d : ChartData Y)

/-- The preimage of the chart `d` under `f`. -/
abbrev chartDivisorCover := (smallEtaleBaseChange f).obj d.obj

/-- The projection of the preimage to the chart. -/
abbrev chartDivisorProjection : (chartDivisorCover f d).left ⟶ Spec d.B :=
  pullback.fst d.obj.hom f

set_option backward.isDefEq.respectTransparency.types false in
/-- The projection is finite. Registered as an instance. -/
instance chartDivisorProjection_finite : IsFinite (chartDivisorProjection f d) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite)
    (IsPullback.of_hasPullback d.obj.hom f).flip ‹IsFinite f›

set_option backward.isDefEq.respectTransparency.types false in
/-- The projection is flat if `f` is. Registered as an instance. -/
instance chartDivisorProjection_flat [Flat f] : Flat (chartDivisorProjection f d) :=
  Flat.isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback d.obj.hom f).flip ‹Flat f›

set_option backward.isDefEq.respectTransparency.types false in
/-- The preimage is noetherian. Registered as an instance. -/
instance chartDivisorCover_noetherian : IsNoetherian (chartDivisorCover f d).left := by
  have h₁ : IsLocallyNoetherian (chartDivisorCover f d).left :=
    LocallyOfFiniteType.isLocallyNoetherian (chartDivisorProjection f d)
  have h₂ : CompactSpace (chartDivisorCover f d).left :=
    QuasiCompact.compactSpace_of_compactSpace (chartDivisorProjection f d)
  exact { toIsLocallyNoetherian := h₁, toCompactSpace := h₂ }

variable (i : _root_.ConnectedComponents (chartDivisorCover f d).left)

set_option backward.isDefEq.respectTransparency.types false in

/-- A connected component of the preimage, as an étale object of `X`. -/
def chartDivisorCoverPiece : X.Etale := by
  let V := chartDivisorCover f d
  have : Etale V.hom := V.prop
  exact Scheme.Etale.mk ((componentOpen i).ι ≫ V.hom)

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartDivisorCoverPiece_preimage :
    ⊤ ≤ (chartDivisorCoverPiece f d i).hom ⁻¹ᵁ (f ⁻¹ᵁ d.U) := by
  intro x _
  let V := chartDivisorCover f d
  let j := (componentOpen i).ι
  have h : V.hom ≫ f = chartDivisorProjection f d ≫ d.obj.hom :=
    pullback.condition.symm
  change f (V.hom (j x)) ∈ d.U
  have hx : f (V.hom (j x)) = d.obj.hom (chartDivisorProjection f d (j x)) := by
    exact congrArg (fun m : V.left ⟶ Y ↦ m (j x)) h
  rw [hx]
  have hmem : d.hU.fromSpec (Spec.map d.φ (chartDivisorProjection f d (j x))) ∈ d.U := by
    change _ ∈ (d.U : Set Y)
    rw [← d.hU.range_fromSpec]
    exact Set.mem_range_self _
  exact hmem

set_option backward.isDefEq.respectTransparency.types false in
/-- Each component is affine. Registered as an instance. -/
instance chartDivisorCoverPiece_affine : IsAffine (chartDivisorCoverPiece f d i).left :=
  chartComponent_isAffine (chartDivisorProjection f d) i

set_option backward.isDefEq.respectTransparency.types false in
include cX in
theorem chartDivisorCoverPiece_integral : IsIntegral (chartDivisorCoverPiece f d i).left :=
  chartComponent_isIntegral (chartEtale_stalk_isDomain cX (chartDivisorCover f d)) i

/-- Each component as an affine integral chart of `X`. -/
def chartDivisorCoverData : ChartData X := by
  letI := chartDivisorCoverPiece_integral f cX d i
  exact chartOfIntegralAffine cX (chartDivisorCoverPiece f d i) (d.hU.preimage f)
    (chartDivisorCoverPiece_preimage f d i)

/-- The chart of a component is the component. -/
def chartDivisorCoverDataIso : (chartDivisorCoverData f cX d i).obj ≅ chartDivisorCoverPiece f d i := by
  letI := chartDivisorCoverPiece_integral f cX d i
  exact chartOfIntegralAffineIso cX (chartDivisorCoverPiece f d i) (d.hU.preimage f)
    (chartDivisorCoverPiece_preimage f d i)

end WeilConjectures.PoincareDuality.TraceFK


