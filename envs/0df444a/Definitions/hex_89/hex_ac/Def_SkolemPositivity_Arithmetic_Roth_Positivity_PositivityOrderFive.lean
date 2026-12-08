-- Prove2me | Definitions.hex_89.hex_ac.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityOrderFive
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_PositivityOrderFive
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:16.75458+00:00
-- url     : https://prove2.me/theorems/89acc4f3-bfc1-5f06-a79c-8d0907bbdc62
-- title:
--   Positivity for order five
-- statement:
--   A statement that computable tests decide positivity and ultimate positivity for list recurrences of order at most 5.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:169

import Mathlib
import Definitions.hex_4f.hex_93.Def_Common_Arithmetic_Roth_Subspace_listRecurrence
import Definitions.hex_1b.hex_b1.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsRecList

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def PositivityOrderFive : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ Common.Arithmetic.Roth.Subspace.listRecurrence a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ Common.Arithmetic.Roth.Subspace.listRecurrence a init m)


