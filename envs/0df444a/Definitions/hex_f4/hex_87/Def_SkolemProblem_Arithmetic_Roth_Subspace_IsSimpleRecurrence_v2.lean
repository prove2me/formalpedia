-- Prove2me | Definitions.hex_f4.hex_87.Def_SkolemProblem_Arithmetic_Roth_Subspace_IsSimpleRecurrence_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_IsSimpleRecurrence_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:25.957071+00:00
-- url     : https://prove2.me/theorems/f4876f82-4fe8-56eb-997c-b0af4157e624
-- title:
--   Simple recurrence with bounded data
-- statement:
--   A predicate on a coefficient vector and sequence: it is a linear recurrence with separable characteristic polynomial, nonzero constant term, and coefficients and initial terms bounded by $H$ in absolute value.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:53

import Mathlib
import Definitions.hex_0f.hex_1d.Def_Common_Arithmetic_Roth_Subspace_IsLinearRecurrence
import Definitions.hex_ad.hex_89.Def_Common_Arithmetic_Roth_Subspace_recurrenceCharPoly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  Common.Arithmetic.Roth.Subspace.IsLinearRecurrence a u ∧ (Common.Arithmetic.Roth.Subspace.recurrenceCharPoly a).Separable ∧ (Common.Arithmetic.Roth.Subspace.recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H


