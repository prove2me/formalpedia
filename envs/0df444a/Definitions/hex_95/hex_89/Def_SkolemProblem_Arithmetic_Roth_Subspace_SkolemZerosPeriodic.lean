-- Prove2me | Definitions.hex_95.hex_89.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemZerosPeriodic
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_SkolemZerosPeriodic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:46.615129+00:00
-- url     : https://prove2.me/theorems/9589e933-4c04-5822-afd0-bee1e8613d36
-- title:
--   Skolem zeros are eventually periodic
-- statement:
--   States that for recurrences with bounded data, the pattern of zeros is periodic with period $P(N)$ from index $B(N,M)$ onward.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:84

import Mathlib
import Definitions.hex_af.hex_7a.Def_SkolemProblem_Arithmetic_Roth_Subspace_ZerosPeriodicFrom
import Definitions.hex_d0.hex_9e.Def_SkolemProblem_Arithmetic_Roth_Subspace_recSeq_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)


