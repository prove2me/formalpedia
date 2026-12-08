-- Prove2me | Definitions.hex_b7.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:18.944906+00:00
-- url     : https://prove2.me/theorems/b778ccdf-b51d-55aa-be25-e19dec51fdaf
-- title:
--   Pair has good reduction at a place
-- statement:
--   A predicate that the curve with its marked point and finite set has etale reduction at a given valuation ring.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:344

import Mathlib
import Definitions.hex_6e.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HasEtaleReduction
import Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries
variable {F : Type} [Field F]
namespace Pair
variable (P : Pair F)

def IsGoodAt (O : ValuationSubring F) : Prop := P.C.HasEtaleReduction (insert P.x.centre P.Δ) O


