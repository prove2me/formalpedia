-- Prove2me | Definitions.hex_b3.hex_c6.Def_WeilConjectures_PoincareDuality_TraceFKChartComponentBaseChange
-- name    : WeilConjectures_PoincareDuality_TraceFKChartComponentBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:43.40618+00:00
-- url     : https://prove2.me/theorems/b3c6508a-25b2-517b-99cc-f440be4f364f
-- title:
--   Base change of a noetherian scheme by its components
-- statement:
--   `chartComponentBaseChange_isColimit`: for $v:B\to W$ with $W$ noetherian, $B$ is the disjoint union of its base changes to the connected components of $W$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_a5.Def_WeilConjectures_PoincareDuality_TraceFKChartComponentGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a noetherian scheme by its components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.CurveTrace.ParallelComponents (componentOpen componentSchemeDesc_isIso)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- `B` is the coproduct of its base changes to the connected components of `W`. -/
def chartComponentBaseChange_isColimit {W B : Scheme.{0}} [IsNoetherian W] (v : B ⟶ W) :
    IsColimit (Cofan.mk B (fun i : _root_.ConnectedComponents W ↦
      pullback.fst v (componentOpen i).ι)) := by
  let π := fun i : _root_.ConnectedComponents W ↦ (componentOpen i).ι
  let c := Cofan.mk B (fun i : _root_.ConnectedComponents W ↦ pullback.fst v (π i))
  have hπ : IsIso (Sigma.desc π) := componentSchemeDesc_isIso
  have hc : IsIso (Sigma.desc c.inj) := FinitaryPreExtensive.isIso_sigmaDesc_fst π v hπ
  exact @Cofan.isColimitOfIsIsoSigmaDesc _ _ _ _ _ c hc

end WeilConjectures.PoincareDuality.TraceFK


