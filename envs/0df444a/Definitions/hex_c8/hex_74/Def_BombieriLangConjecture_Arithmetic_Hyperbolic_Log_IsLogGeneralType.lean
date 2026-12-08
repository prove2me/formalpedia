-- Prove2me | Definitions.hex_c8.hex_74.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_IsLogGeneralType
-- name    : BombieriLangConjecture_Arithmetic_Hyperbolic_Log_IsLogGeneralType
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:47.060468+00:00
-- url     : https://prove2.me/theorems/c874ca4c-ab76-5555-9121-7af2e047aecd
-- title:
--   Log general type condition for a point
-- statement:
--   A predicate saying a point has transcendence degree $n$ and there are $n+1$ pluriforms with independent ratios, each logarithmic on every valuation subring containing the base field.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:201

import Mathlib
import Definitions.hex_49.hex_2a.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_IsLogOn
import Definitions.hex_32.hex_99.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_HasTrdeg
import Definitions.hex_18.hex_23.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IndependentRatios

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
open MvPolynomial Filter CategoryTheory AlgebraicGeometry
namespace Arithmetic.Hyperbolic.Log
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := Common.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → Common.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m), Common.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)


