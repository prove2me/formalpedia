-- Prove2me | Definitions.hex_0f.hex_1d.Def_Common_Arithmetic_Roth_Subspace_IsLinearRecurrence
-- name    : Common_Arithmetic_Roth_Subspace_IsLinearRecurrence
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:12.467808+00:00
-- url     : https://prove2.me/theorems/0f1dc92f-d05e-55cd-9487-029fc72ad29c
-- title:
--   Linear recurrence relation
-- statement:
--   A predicate that an integer sequence $u$ satisfies $u(m+k) = \sum_i a_i u(m+i)$ for all $m$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:16 (identical copy shared by SkolemPositivity.lean, SkolemProblem.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)


