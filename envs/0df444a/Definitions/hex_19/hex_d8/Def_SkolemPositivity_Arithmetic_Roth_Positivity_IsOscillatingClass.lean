-- Prove2me | Definitions.hex_19.hex_d8.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsOscillatingClass
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_IsOscillatingClass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:54.923496+00:00
-- url     : https://prove2.me/theorems/19d87bc2-8a54-526f-a9b2-cf24475f3a74
-- title:
--   Oscillating class
-- statement:
--   A predicate that the dominant leading term is negative for some $m$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:99

import Mathlib
import Definitions.hex_5c.hex_71.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantLead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def IsOscillatingClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead β Q m < 0


