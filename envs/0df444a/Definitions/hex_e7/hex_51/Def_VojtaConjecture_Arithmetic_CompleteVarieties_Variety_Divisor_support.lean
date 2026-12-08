-- Prove2me | Definitions.hex_e7.hex_51.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_support
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_support
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:05.974737+00:00
-- url     : https://prove2.me/theorems/e751815f-2426-5a31-ba2a-81da34d29cb3
-- title:
--   Support of a divisor
-- statement:
--   The set of points where the local equation of the divisor is not a unit.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:152

import Mathlib
import Definitions.hex_85.hex_e1.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor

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
namespace Divisor
variable (D : V.Divisor)

def support : Set V.X := {x | ¬ IsUnitAt x (D.eqn x)}


