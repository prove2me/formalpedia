-- Prove2me | Definitions.hex_c8.hex_e0.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemBound
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_SkolemBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:53.652817+00:00
-- url     : https://prove2.me/theorems/c8e04ef6-3113-584b-8b45-7c62ae7590c6
-- title:
--   Skolem bound property
-- statement:
--   A predicate on a bound function $B$: whenever a recurrence with coefficients and initial values bounded by $M$ hits zero, it does so at some index at most $B(N,M)$.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:26

import Mathlib
import Definitions.hex_d0.hex_9e.Def_SkolemProblem_Arithmetic_Roth_Subspace_recSeq_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0


