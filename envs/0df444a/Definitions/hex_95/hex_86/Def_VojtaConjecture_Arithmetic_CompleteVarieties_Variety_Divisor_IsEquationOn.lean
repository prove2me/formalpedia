-- Prove2me | Definitions.hex_95.hex_86.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsEquationOn
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsEquationOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:00.594542+00:00
-- url     : https://prove2.me/theorems/9586d6e5-9944-584b-b210-f0cdb61eb43a
-- title:
--   Local equation on an affine open
-- statement:
--   A predicate saying $f$ differs from the divisor's local equation by a unit at every point of the affine open.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:150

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

def IsEquationOn (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt x (f / D.eqn x)


