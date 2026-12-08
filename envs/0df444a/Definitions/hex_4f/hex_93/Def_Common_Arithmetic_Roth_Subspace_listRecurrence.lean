-- Prove2me | Definitions.hex_4f.hex_93.Def_Common_Arithmetic_Roth_Subspace_listRecurrence
-- name    : Common_Arithmetic_Roth_Subspace_listRecurrence
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:33.534003+00:00
-- url     : https://prove2.me/theorems/4f930c79-8e0b-580e-8082-7df3cf567eeb
-- title:
--   Terms of a list recurrence
-- statement:
--   The $m$-th term of the sequence obtained by iterating the recurrence step on an initial list.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:51 (identical copy shared by SkolemPositivity.lean, SkolemProblem.lean)

import Mathlib
import Definitions.hex_06.hex_ae.Def_Common_Arithmetic_Roth_Subspace_recurrenceStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0


