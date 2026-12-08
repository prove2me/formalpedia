-- Prove2me | Definitions.hex_36.hex_16.Def_FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_NoIntPairing_v2
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_BinaryValues_NoIntPairing_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:59.629118+00:00
-- url     : https://prove2.me/theorems/3616c19d-8011-527e-add6-33f1b22f7f45
-- title:
--   No polynomial pairs the integers
-- statement:
--   A statement that no two-variable rational polynomial gives a bijection from integer pairs to the integers.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:27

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

def NoIntPairing : Prop := ∀ f : Common.Arithmetic.Deduction.BinaryValues.BinaryPolynomial, ¬ Set.BijOn (Common.Arithmetic.Deduction.BinaryValues.integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))


