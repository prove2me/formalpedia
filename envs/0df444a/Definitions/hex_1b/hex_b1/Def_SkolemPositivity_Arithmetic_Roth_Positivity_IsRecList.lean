-- Prove2me | Definitions.hex_1b.hex_b1.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsRecList
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_IsRecList
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:33.143127+00:00
-- url     : https://prove2.me/theorems/1bb1968e-3ba6-5248-bd62-5608384a50a2
-- title:
--   Recurrence from lists
-- statement:
--   A predicate that the initial list has the same length as the coefficient list and the characteristic polynomial has nonzero constant term.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:75

import Mathlib
import Definitions.hex_ad.hex_89.Def_Common_Arithmetic_Roth_Subspace_recurrenceCharPoly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def IsRecList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (Common.Arithmetic.Roth.Subspace.recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0


