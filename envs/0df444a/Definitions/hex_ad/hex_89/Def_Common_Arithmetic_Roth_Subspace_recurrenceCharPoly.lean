-- Prove2me | Definitions.hex_ad.hex_89.Def_Common_Arithmetic_Roth_Subspace_recurrenceCharPoly
-- name    : Common_Arithmetic_Roth_Subspace_recurrenceCharPoly
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:12.083822+00:00
-- url     : https://prove2.me/theorems/ad89760c-ea74-586a-a956-546216f7a917
-- title:
--   Characteristic polynomial of a recurrence
-- statement:
--   The rational polynomial $X^k - \sum_i a_i X^i$ attached to the coefficient vector.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:19 (identical copy shared by SkolemPositivity.lean, SkolemProblem.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)


