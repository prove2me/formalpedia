-- Prove2me | Definitions.hex_0c.hex_da.Def_WeilConjectures_Etale_TraceFlatSupportCounitMate
-- name    : WeilConjectures_Etale_TraceFlatSupportCounitMate
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:14:04.170657+00:00
-- url     : https://prove2.me/theorems/0cdafe23-7d46-5021-9431-c457c6a46266
-- title:
--   The mate of restriction along a cartesian square
-- statement:
--   For a cartesian square $U'=U\times_PP'$ with $j:U\to P$, $j':U'\to P'$ étale and $i:P'\to P$, `restrCartesianMate` is the natural map $u^{*}j^{*}\to j'^{*}i^{*}$ obtained as the mate of the base change isomorphism for pushforwards.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The mate of restriction along a cartesian square -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)

/-- The mate `u^* ∘ j^* ⟶ j'^* ∘ i^*` for a cartesian square. -/
def restrCartesianMate : restr j ⋙ PB u ⟶ PB i ⋙ restr j' :=
  ((mateEquiv (adj i) (adj u)).symm
    (restrCartesianPushforwardIso j i u j' h).hom).natTrans

end WeilConjectures.Etale.TraceFlat


