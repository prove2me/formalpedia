-- Prove2me | Definitions.hex_c4.hex_96.Def_FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_NotOntoNat_v2
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_NotOntoNat_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:57.102486+00:00
-- url     : https://prove2.me/theorems/c496b479-5e9a-506a-a4d8-f21e4a00ad8f
-- title:
--   No integer polynomial is onto the naturals
-- statement:
--   A statement that no two-variable rational polynomial takes exactly the natural numbers as values on integer pairs.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:21

import Mathlib
import Definitions.hex_b1.hex_f5.Def_Common_Arithmetic_Deduction_BinaryValues_integerEvaluation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

def NotOntoNat : Prop := ∀ f : Common.Arithmetic.Deduction.BinaryValues.BinaryPolynomial, Set.range (Common.Arithmetic.Deduction.BinaryValues.integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)


