-- Prove2me | Definitions.hex_ef.hex_58.Def_WeilConjectures_CurveTrace_LccCurveFiniteMap
-- name    : WeilConjectures_CurveTrace_LccCurveFiniteMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:54.601223+00:00
-- url     : https://prove2.me/theorems/ef58a686-5c9e-5fd5-a700-d430f5feb420
-- title:
--   Generic points of curves
-- statement:
--   For integral curves smooth of relative dimension $1$ over $k$: the generic point is not closed, and a dominant morphism sends generic point to generic point.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_52.Def_WeilConjectures_CurveTrace_LccCurveOpenModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic points of curves -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (d : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 d]

include d in

theorem generic_not_closed : ¬ IsClosed ({genericPoint Y} : Set Y) := by
  intro h
  have := WeilConjectures.Curve.isDVR_stalk d (genericPoint Y) h
  exact IsDiscreteValuationRing.not_isField Y.functionField (Field.toIsField _)

theorem map_generic (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  apply IsGenericPoint.eq _ (genericPoint_spec Y)
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec X).image f.continuous

end WeilConjectures.CurveTrace.CurveExtension


