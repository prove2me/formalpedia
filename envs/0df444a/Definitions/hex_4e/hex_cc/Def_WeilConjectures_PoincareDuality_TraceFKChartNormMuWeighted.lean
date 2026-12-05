-- Prove2me | Definitions.hex_4e.hex_cc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:07.242321+00:00
-- url     : https://prove2.me/theorems/4ecca529-1c53-5ee5-87b9-70e70d5d2587
-- title:
--   Values of units
-- statement:
--   `chartUnitValue z` is the element of $K$ of a unit; `chartUnitValueHom` the corresponding homomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Definitions.hex_8f.hex_f3.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuPoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Values of units -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The element of `K` underlying a unit. -/
def chartUnitValue {K : Type} [Field K] (z : ToType (unitsAb.obj (.of K))) : K :=
  (Additive.toMul z.down : Kˣ).val

/-- `chartUnitValue` as a monoid homomorphism. -/
private def chartUnitValueHom (K : Type) [Field K] :
    Multiplicative (ToType (unitsAb.obj (.of K))) →* K where
  toFun z := chartUnitValue z.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

end WeilConjectures.PoincareDuality.TraceFK


