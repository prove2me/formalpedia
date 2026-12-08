-- Prove2me | Definitions.hex_06.hex_ae.Def_Common_Arithmetic_Roth_Subspace_recurrenceStep
-- name    : Common_Arithmetic_Roth_Subspace_recurrenceStep
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:13.711826+00:00
-- url     : https://prove2.me/theorems/06ae23e4-1832-51d9-acd1-46f0a1d81bfb
-- title:
--   One step of a list recurrence
-- statement:
--   The operation on a list that drops its head and appends the dot product of the coefficient list with it.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:49 (identical copy shared by SkolemPositivity.lean, SkolemProblem.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]


