-- Prove2me | Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:25:01.855159+00:00
-- url     : https://prove2.me/theorems/cdcede76-f079-5690-a218-d4b72eb559d1
-- title:
--   Extension by zero on derived categories
-- statement:
--   `shriekD j`: $j_!$ on bounded-below derived categories.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_56.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbBounds
import Definitions.hex_6a.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeAmplitude

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero on derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory ZeroObject
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (mapPlus)



namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek_2 {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

/-- Extension by zero on bounded-below derived categories. -/
private abbrev shriekD {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] := mapPlus (shriek j)

end WeilConjectures.PoincareDuality.TraceFK


