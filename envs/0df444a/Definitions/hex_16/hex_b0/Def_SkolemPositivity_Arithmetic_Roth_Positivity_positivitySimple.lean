-- Prove2me | Definitions.hex_16.hex_b0.Def_SkolemPositivity_Arithmetic_Roth_Positivity_positivitySimple
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_positivitySimple
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:51.622099+00:00
-- url     : https://prove2.me/theorems/16b0193b-e834-5453-9337-9d61d41c9f60
-- title:
--   Positivity for simple recurrences
-- statement:
--   A statement that a computable test decides whether a simple list recurrence is nonnegative for all $m$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:189

import Mathlib
import Definitions.hex_cd.hex_f1.Def_Common_Arithmetic_Roth_Subspace_IsSimpleList
import Definitions.hex_4f.hex_93.Def_Common_Arithmetic_Roth_Subspace_listRecurrence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def positivitySimple : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, Common.Arithmetic.Roth.Subspace.IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ Common.Arithmetic.Roth.Subspace.listRecurrence a init m)


