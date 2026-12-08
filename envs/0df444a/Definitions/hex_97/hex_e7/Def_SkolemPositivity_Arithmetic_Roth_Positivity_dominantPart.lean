-- Prove2me | Definitions.hex_97.hex_e7.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantPart
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_dominantPart
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:21.783468+00:00
-- url     : https://prove2.me/theorems/97e7a191-fb0c-5506-9324-8bd8513e656b
-- title:
--   Dominant part
-- statement:
--   The real part of the sum of polynomial values times powers of the base over dominant indices.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:84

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

def dominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).re


