-- Prove2me | Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:16.905332+00:00
-- url     : https://prove2.me/theorems/b466048a-611c-55dd-9a41-5d91fcd1c0ad
-- title:
--   Degree of a pointed pair
-- statement:
--   The sum of residue degrees over the points of the finite set in a pointed curve pair.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:342

import Mathlib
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

def degree : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y


