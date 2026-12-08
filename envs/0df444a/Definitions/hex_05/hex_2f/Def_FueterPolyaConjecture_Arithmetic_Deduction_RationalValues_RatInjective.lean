-- Prove2me | Definitions.hex_05.hex_2f.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_RatInjective
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_RatInjective
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:21.558348+00:00
-- url     : https://prove2.me/theorems/052faa5f-1060-56b4-a839-06daf1cf1e25
-- title:
--   Injectivity of $x^n+3y^n$ beyond a threshold
-- statement:
--   A predicate saying that for all odd $n$ greater than $N$, the map $(x,y)\mapsto x^n+3y^n$ is injective on pairs of rationals.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:40

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

def RatInjective (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n


