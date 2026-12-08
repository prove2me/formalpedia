-- Prove2me | Definitions.hex_a2.hex_0f.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsRecurrence_v2
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_IsRecurrence_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:23.911493+00:00
-- url     : https://prove2.me/theorems/a20f2e81-b879-5c48-966d-986aeb9369ab
-- title:
--   Bounded integer recurrence
-- statement:
--   A predicate that an integer sequence satisfies a linear recurrence with nonzero constant term in its characteristic polynomial, with coefficients and initial terms bounded by $H$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:67

import Mathlib
import Definitions.hex_0f.hex_1d.Def_Common_Arithmetic_Roth_Subspace_IsLinearRecurrence
import Definitions.hex_ad.hex_89.Def_Common_Arithmetic_Roth_Subspace_recurrenceCharPoly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def IsRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  Common.Arithmetic.Roth.Subspace.IsLinearRecurrence a u ∧ (Common.Arithmetic.Roth.Subspace.recurrenceCharPoly a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H


