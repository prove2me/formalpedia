-- Prove2me | Definitions.hex_0e.hex_ca.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassDichotomyEffective
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_ClassDichotomyEffective
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:41.570041+00:00
-- url     : https://prove2.me/theorems/0eca6861-cb47-5394-a713-5c05297f91be
-- title:
--   Effective class dichotomy
-- statement:
--   A statement that computable bounds $N$ and $N'$ give the class dichotomy for a given property.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:142

import Mathlib
import Definitions.hex_2c.hex_7d.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassDichotomyWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def ClassDichotomyEffective (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith P N N'


