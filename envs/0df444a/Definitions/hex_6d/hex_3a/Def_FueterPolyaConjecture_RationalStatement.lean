-- Prove2me | Definitions.hex_6d.hex_3a.Def_FueterPolyaConjecture_RationalStatement
-- name    : FueterPolyaConjecture_RationalStatement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:32.295755+00:00
-- url     : https://prove2.me/theorems/6d3a4387-fe70-5ad2-b3c7-ea8efc653317
-- title:
--   Fueter-Polya rational statement with constant
-- statement:
--   For a natural number $c$, the statement that no polynomial pairs the rationals, and that $x^n+3y^n$ is injective on rational pairs for odd $n$ beyond $24+2c$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:272

import Mathlib
import Definitions.hex_e3.hex_e1.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_NoRatPairing
import Definitions.hex_05.hex_2f.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_RatInjective

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture

def RationalStatement (c : ℕ) : Prop :=
  Arithmetic.Deduction.RationalValues.NoRatPairing ∧
  ∀ A : ℕ, A = c → Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * A)


