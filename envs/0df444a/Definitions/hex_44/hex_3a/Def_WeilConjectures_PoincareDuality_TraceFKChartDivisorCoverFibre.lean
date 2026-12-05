-- Prove2me | Definitions.hex_44.hex_3a.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorCoverFibre
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorCoverFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:44.612888+00:00
-- url     : https://prove2.me/theorems/443a3500-fad2-5a75-ad18-1b524f6dc503
-- title:
--   Fibres of the preimage of a chart
-- statement:
--   Points above $y$ in the preimage are the points above $y$ in its components.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_97.hex_2c.Def_WeilConjectures_Etale_TraceFlatPiece
import Definitions.hex_e2.hex_0a.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorCoverMaps

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibres of the preimage of a chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat (piecePoint piecePoint_bijective)
open WeilConjectures.CurveTrace.ParallelComponents (componentOpen)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  (d : ChartData Y)

/-- The connected components of the preimage. -/
private abbrev chartDivisorFibreIndex := _root_.ConnectedComponents (chartDivisorCover f d).left

local notation "I" => chartDivisorFibreIndex f d
set_option quotPrecheck false in
local notation "p" => chartDivisorProjection f d

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartDivisorCoverInclusion_range (i : I) :
    Set.range (chartDivisorCoverInclusion f cX d i).left = (componentOpen i : Set _) := by
  let e := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso (chartDivisorCoverDataIso f cX d i)
  change Set.range ((e.hom ≫ (componentOpen i).ι : _ ⟶ _) : _ → _) = _
  exact (range_eq_range_of_surjective _ _ e.hom rfl).trans (Scheme.Opens.range_ι _)

set_option backward.isDefEq.respectTransparency.types false in

/-- Points above `y` are points above `y` in the components. -/
def chartDivisorCoverFibreEquiv (y : Spec (.of k) ⟶ Spec d.B) :
    (Σ i : I, FibPt (chartDivisorCoverMap f cX d i) y) ≃ FibPt p y := by
  let e := fun i : I ↦ (chartDivisorCoverInclusion f cX d i).left
  apply Equiv.ofBijective (fun t ↦ piecePoint p y (e t.1) t.2)
  apply piecePoint_bijective
  · intro i
    let E := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso (chartDivisorCoverDataIso f cX d i)
    let U : (chartDivisorCover f d).left.Opens := componentOpen i
    have hU : IsOpenImmersion U.ι := inferInstance
    change IsOpenImmersion (E.hom ≫ U.ι)
    exact MorphismProperty.comp_mem (@IsOpenImmersion) E.hom U.ι
      (MorphismProperty.of_isIso @IsOpenImmersion E.hom) hU
  · apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨_root_.ConnectedComponents.mk x, ?_⟩
    rw [chartDivisorCoverInclusion_range]
    rfl
  · intro i j hij
    change Disjoint (Set.range (chartDivisorCoverInclusion f cX d i).left)
      (Set.range (chartDivisorCoverInclusion f cX d j).left)
    rw [chartDivisorCoverInclusion_range, chartDivisorCoverInclusion_range]
    exact Set.disjoint_left.mpr fun _ hx hy ↦ hij (hx.symm.trans hy)

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- Rational points above `y` in a component. -/
def chartDivisorCoverRationalFibreEquiv
    (y : (etalePt (kPts cY)).obj d.obj) (i : I) :
    FibPt (chartDivisorCoverMap f cX d i) y.1 ≃
      {l : (etalePt (kPts cX)).obj (chartDivisorCoverData f cX d i).obj //
        l.1 ≫ chartDivisorCoverMap f cX d i = y.1} where
  toFun t := ⟨⟨t.1, by
    let a := chartDivisorCoverMap f cX d i
    let D := chartDivisorCoverData f cX d i
    change (t.1 ≫ D.obj.hom) ≫ cX = 𝟙 _
    have h := chartDivisorCoverMap_over f cX d i cY hf
    calc
      _ = t.1 ≫ (D.obj.hom ≫ cX) := Category.assoc _ _ _
      _ = t.1 ≫ (a ≫ d.obj.hom ≫ cY) := congrArg (t.1 ≫ ·) h.symm
      _ = (t.1 ≫ a) ≫ d.obj.hom ≫ cY := (Category.assoc _ _ _).symm
      _ = y.1 ≫ d.obj.hom ≫ cY := congrArg (· ≫ d.obj.hom ≫ cY) t.2
      _ = _ := (Category.assoc _ _ _).symm.trans y.2⟩, t.2⟩
  invFun t := ⟨t.1.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end WeilConjectures.PoincareDuality.TraceFK


