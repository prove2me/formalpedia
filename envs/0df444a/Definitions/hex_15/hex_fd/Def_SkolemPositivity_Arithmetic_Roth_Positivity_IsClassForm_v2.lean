-- Prove2me | Definitions.hex_15.hex_fd.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsClassForm_v2
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_IsClassForm_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:32.915371+00:00
-- url     : https://prove2.me/theorems/15fd2edb-e2da-5311-8e64-76368f181923
-- title:
--   Class form of a sequence
-- statement:
--   A predicate that the subsequence $u(Lm+r)$ equals an exponential polynomial sum with distinct nonzero bases and nonzero polynomials.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:71

import Mathlib
import Definitions.hex_a7.hex_99.Def_SkolemPositivity_Arithmetic_Roth_Subspace_expPolySum_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m


