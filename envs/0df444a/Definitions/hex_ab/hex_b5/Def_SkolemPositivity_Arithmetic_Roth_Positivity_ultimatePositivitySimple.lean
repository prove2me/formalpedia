-- Prove2me | Definitions.hex_ab.hex_b5.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ultimatePositivitySimple
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_ultimatePositivitySimple
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:06.125993+00:00
-- url     : https://prove2.me/theorems/abb5211b-6326-5f77-a15f-962984bf1b3a
-- title:
--   Ultimate positivity for simple recurrences
-- statement:
--   A statement that a computable test decides whether a simple list recurrence is eventually nonnegative.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:193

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

def ultimatePositivitySimple : Prop :=
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, Common.Arithmetic.Roth.Subspace.IsSimpleList a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ Common.Arithmetic.Roth.Subspace.listRecurrence a init m)


