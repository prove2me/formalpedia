-- Prove2me | Definitions.hex_d7.hex_f2.Def_SkolemProblem_Arithmetic_Roth_Subspace_PositivityThresholdWith_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_PositivityThresholdWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:51.283725+00:00
-- url     : https://prove2.me/theorems/d7f2bc92-09fb-5769-bc42-3cba8f06053a
-- title:
--   Positivity threshold property
-- statement:
--   A predicate on a function $N(k,H)$: for simple recurrences, if all terms are eventually nonnegative then all terms from index $N(k,H)$ on are nonnegative.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:124

import Mathlib
import Definitions.hex_f4.hex_87.Def_SkolemProblem_Arithmetic_Roth_Subspace_IsSimpleRecurrence_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m


