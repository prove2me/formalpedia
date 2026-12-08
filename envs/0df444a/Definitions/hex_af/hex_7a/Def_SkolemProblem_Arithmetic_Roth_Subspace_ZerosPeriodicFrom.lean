-- Prove2me | Definitions.hex_af.hex_7a.Def_SkolemProblem_Arithmetic_Roth_Subspace_ZerosPeriodicFrom
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_ZerosPeriodicFrom
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:18.220576+00:00
-- url     : https://prove2.me/theorems/af7ac397-a120-51bd-8cd3-e0d6ea9a7a44
-- title:
--   Zeros periodic from a threshold
-- statement:
--   A predicate on a sequence: beyond index $B$, whether a term is zero depends only on its index modulo $L$.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:69

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)


