-- Prove2me | Definitions.hex_41.hex_01.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionUnits
-- name    : WeilConjectures_Etale_TraceFlatSupportRestrictionUnits
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:19.291328+00:00
-- url     : https://prove2.me/theorems/41010dd8-b45b-5550-a2e2-bf021a82272c
-- title:
--   Units of pullback and the restriction mate
-- statement:
--   For a cartesian square of étale maps and $G$ on $P_{ét}$, the unit of $i^{*}\dashv i_*$ is compatible with the restriction mate (`restrCartesianMate_unit`) and with the base change map (`pullback_unit_bcMap_flip`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_1d.Def_WeilConjectures_CurveTrace_TraceCurveBaseChangeMate
import Definitions.hex_e9.hex_4e.Def_WeilConjectures_Etale_TraceFlatPullbackSquareSymmetry
import Definitions.hex_0c.hex_da.Def_WeilConjectures_Etale_TraceFlatSupportCounitMate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Units of pullback and the restriction mate -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
open WeilConjectures.TraceFormula.Additivity (sqPullIso unitI)
open WeilConjectures.CurveTrace.Trace.Curve.FinalMate (pullback_unit_bcMap)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i) (G : SmallEtaleAbelianSheaf P)

set_option backward.isDefEq.respectTransparency.types false in

theorem restrCartesianMate_unit :
    (restr j).map (unitI i G) ≫
        (restrCartesianPushforwardIso j i u j' h).hom.app ((PB i).obj G) =
      (adj u).unit.app ((restr j).obj G) ≫
        (PF u).map ((restrCartesianMate j i u j' h).app G) :=
  unit_mateEquiv_symm (adj i) (adj u) (restrCartesianPushforwardIso j i u j' h).hom G

omit [Etale j] [Etale j'] in
set_option backward.isDefEq.respectTransparency.types false in

theorem pullback_unit_bcMap_flip :
    (PB j).map (unitI i G) ≫ (bcMap h.flip).app ((PB i).obj G) =
      (adj u).unit.app ((PB j).obj G) ≫
        (PF u).map ((sqPullIso j i j' u h.w.symm).hom.app G) := by
  let η := (adj u).unit.app ((PB j).obj G)
  have e := sqPullIso_flip_inv_nat j i u j' h.w
  exact (pullback_unit_bcMap h.flip G).trans
    (congrArg (fun k : PB j ⋙ PB u ⟶ PB i ⋙ PB j' ↦ η ≫ (PF u).map (k.app G)) e)

end WeilConjectures.Etale.TraceFlat


