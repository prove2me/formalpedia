-- Prove2me | Definitions.hex_cd.hex_f1.Def_Common_Arithmetic_Roth_Subspace_IsSimpleList
-- name    : Common_Arithmetic_Roth_Subspace_IsSimpleList
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:25.663271+00:00
-- url     : https://prove2.me/theorems/cdf18d7d-b03e-5df3-8897-d70b2d83dc6c
-- title:
--   Simple list recurrence
-- statement:
--   A predicate that the initial list has the right length and the characteristic polynomial is separable with nonzero constant term.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:53 (identical copy shared by SkolemPositivity.lean, SkolemProblem.lean)

import Mathlib
import Definitions.hex_ad.hex_89.Def_Common_Arithmetic_Roth_Subspace_recurrenceCharPoly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0


