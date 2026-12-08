-- Prove2me | Definitions.hex_88.hex_ab.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityDecisionOn
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_PositivityDecisionOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:29.758337+00:00
-- url     : https://prove2.me/theorems/88abeb15-8798-50e9-880f-5c73e37d9817
-- title:
--   Positivity decidable on a class property
-- statement:
--   A predicate that a computable test decides whether a list recurrence is nonnegative for all $m$, whenever its classes satisfy the property.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:145

import Mathlib
import Definitions.hex_4f.hex_93.Def_Common_Arithmetic_Roth_Subspace_listRecurrence
import Definitions.hex_24.hex_5b.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassesSatisfy
import Definitions.hex_1b.hex_b1.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsRecList

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def PositivityDecisionOn (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList a init →
    ClassesSatisfy P a.length (Common.Arithmetic.Roth.Subspace.listRecurrence a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ Common.Arithmetic.Roth.Subspace.listRecurrence a init m)


