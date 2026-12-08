-- Prove2me | Definitions.hex_30.hex_03.Def_SkolemProblem_Arithmetic_Roth_Subspace_PositivityFiniteWith_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_PositivityFiniteWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:47.099667+00:00
-- url     : https://prove2.me/theorems/300327ec-efee-58bf-a9a1-6a865318895a
-- title:
--   Positivity finite-check property
-- statement:
--   A predicate on a function $N(k,H)$: for simple recurrences, nonnegativity of the first $N(k,H)$ terms implies all terms are nonnegative.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:128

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

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m


