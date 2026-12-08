-- Prove2me | Definitions.hex_d1.hex_b6.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsSection
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsSection
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:01.525716+00:00
-- url     : https://prove2.me/theorems/d1b6c654-53d5-5419-a3a0-c2a48e8fddbf
-- title:
--   Section of a divisor power
-- statement:
--   A predicate saying $f$ times the $m$-th power of the local equation is regular everywhere.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:154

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

def IsSection (m : ℕ) (f : V.K) : Prop := ∀ x, IsRegularAt x (f * D.eqn x ^ m)


