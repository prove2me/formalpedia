-- Prove2me | Definitions.hex_a2.hex_d4.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantCount
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_dominantCount
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:24.990639+00:00
-- url     : https://prove2.me/theorems/a2d45318-40a6-57d1-84cd-bb96b3890164
-- title:
--   Dominant count
-- statement:
--   The sum over dominant indices of the polynomial degree plus one.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:93

import Mathlib
import Definitions.hex_12.hex_5c.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantIndices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def dominantCount {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices β, ((Q i).natDegree + 1)


