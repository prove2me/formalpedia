-- Prove2me | Definitions.hex_78.hex_50.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsCanonical
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsCanonical
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:07.042828+00:00
-- url     : https://prove2.me/theorems/7850efd0-9865-5c2b-acf3-a20572527c31
-- title:
--   Canonical divisor
-- statement:
--   A divisor is canonical when it is the divisor of some top-degree differential form.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:162

import Mathlib
import Definitions.hex_da.hex_58.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsDivisorOf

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

def IsCanonical : Prop := ∃ ω, D.IsDivisorOf ω


