-- Prove2me | Definitions.hex_86.hex_5b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsUnitAt
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsUnitAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:47.621021+00:00
-- url     : https://prove2.me/theorems/865bd53d-2bd7-5fd1-89b8-7d18629ec4f9
-- title:
--   Unit at a point
-- statement:
--   A predicate saying a rational function is nonzero and both it and its inverse are regular at the point.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:129

import Mathlib
import Definitions.hex_6c.hex_18.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_K
import Definitions.hex_6c.hex_2d.Def_VojtaConjecture_Arithmetic_VojtaInequality_SchemeSetting_IsRegularAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter Arithmetic.VojtaInequality.SchemeSetting
namespace Variety
variable {k : Type} [Field k] (V : Variety k)
variable {V}

def IsUnitAt (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ IsRegularAt x f ∧ IsRegularAt x f⁻¹


