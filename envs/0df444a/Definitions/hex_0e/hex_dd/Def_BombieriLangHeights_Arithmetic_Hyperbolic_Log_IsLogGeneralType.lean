-- Prove2me | Definitions.hex_0e.hex_dd.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Log_IsLogGeneralType
-- name    : BombieriLangHeights_Arithmetic_Hyperbolic_Log_IsLogGeneralType
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:19.296555+00:00
-- url     : https://prove2.me/theorems/0eddc025-02dd-5019-991c-29062e87e42d
-- title:
--   Log general type condition for a point
-- statement:
--   A predicate saying a point has transcendence degree $n$ and there are $n+1$ pluriforms with independent ratios, each logarithmic on every valuation subring containing the base field.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:265

import Mathlib
import Definitions.hex_f3.hex_f5.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Log_IsLogOn
import Definitions.hex_32.hex_99.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_HasTrdeg
import Definitions.hex_18.hex_23.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IndependentRatios

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
open MvPolynomial Filter CategoryTheory AlgebraicGeometry
namespace Arithmetic.Hyperbolic.Log
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := Common.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → Common.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m), Common.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)


