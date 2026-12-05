-- Prove2me | Definitions.hex_f7.hex_3d.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericCover
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericCover
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:44.791158+00:00
-- url     : https://prove2.me/theorems/f73db6b5-a9c6-5c73-829f-570c76e6bba7
-- title:
--   The generic fibre of the preimage of a chart
-- statement:
--   `chartDivisorGeneric_isColimit`: the generic fibre of the preimage of $d$ is the disjoint union of the generic fibres of its components.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d8.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKChartCofanChangeIso
import Definitions.hex_b3.hex_c6.Def_WeilConjectures_PoincareDuality_TraceFKChartComponentBaseChange
import Definitions.hex_6b.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGenericPieces

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic fibre of the preimage of a chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents (componentOpen)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (d : ChartData Y)

set_option backward.isDefEq.respectTransparency.types false in

/-- The generic fibre of the preimage is the coproduct of those of its components. -/
def chartDivisorGeneric_isColimit :
    let g := Spec.map (chartFunctionFieldMap f)
    let Vg := (smallEtaleBaseChange (genericMap Y)).obj d.obj
    IsColimit (Cofan.mk ((smallEtaleBaseChange g).obj Vg).left
      (fun i ↦ chartDivisorGenericInclusion f cX d i)) := by
  let W := chartDivisorCover f d
  let w := chartNormSquareRestrictionIso (chartGenericMap_isPullback f) d.obj
  let p := pullback.fst W.hom (genericMap X)
  let e := fun i : _root_.ConnectedComponents W.left ↦
    (chartDivisorCoverBaseChange_pullback f cX d i (genericMap X)).isoPullback
  let j := fun i : _root_.ConnectedComponents W.left ↦ pullback.fst p (componentOpen i).ι
  let h := chartCofanChangeIso e w j (@chartComponentBaseChange_isColimit W.left _ (chartDivisorCover_noetherian f d) p)
  refine IsColimit.ofIsoColimit h (Cofan.ext (Iso.refl _) fun i ↦ ?_)
  simp only [Iso.refl_hom, Category.comp_id]
  change (e i).hom ≫ j i ≫ w.inv =
    ((smallEtaleBaseChange (genericMap X)).map (chartDivisorCoverInclusion f cX d i)).left ≫ w.inv
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ w.inv)
      (IsPullback.isoPullback_hom_fst (chartDivisorCoverBaseChange_pullback f cX d i (genericMap X))))

end WeilConjectures.PoincareDuality.TraceFK


