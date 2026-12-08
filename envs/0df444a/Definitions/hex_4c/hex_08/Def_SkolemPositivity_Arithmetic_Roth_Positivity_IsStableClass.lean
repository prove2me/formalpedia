-- Prove2me | Definitions.hex_4c.hex_08.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsStableClass
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_IsStableClass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:42.084623+00:00
-- url     : https://prove2.me/theorems/4c08bd5f-aa39-5615-ad7c-c3b9525bc0f3
-- title:
--   Stable class
-- statement:
--   A predicate that the dominant part is nonnegative for all $m$ once $x$ is large enough.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:96

import Mathlib
import Definitions.hex_97.hex_e7.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantPart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def IsStableClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m


