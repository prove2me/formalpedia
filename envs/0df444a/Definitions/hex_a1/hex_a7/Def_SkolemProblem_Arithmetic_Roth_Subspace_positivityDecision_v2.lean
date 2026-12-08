-- Prove2me | Definitions.hex_a1.hex_a7.Def_SkolemProblem_Arithmetic_Roth_Subspace_positivityDecision_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_positivityDecision_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:51.653706+00:00
-- url     : https://prove2.me/theorems/a1a7e39b-633a-5cce-926f-2b2de2415fe6
-- title:
--   Positivity is decidable
-- statement:
--   States that there is a computable test deciding whether a simple recurrence given by lists has only nonnegative terms.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:156

import Mathlib
import Definitions.hex_cd.hex_f1.Def_Common_Arithmetic_Roth_Subspace_IsSimpleList
import Definitions.hex_4f.hex_93.Def_Common_Arithmetic_Roth_Subspace_listRecurrence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def positivityDecision : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, Common.Arithmetic.Roth.Subspace.IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ Common.Arithmetic.Roth.Subspace.listRecurrence a init m)


