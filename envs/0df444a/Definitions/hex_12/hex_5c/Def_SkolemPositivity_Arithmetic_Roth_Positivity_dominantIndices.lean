-- Prove2me | Definitions.hex_12.hex_5c.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantIndices
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_dominantIndices
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:04.860436+00:00
-- url     : https://prove2.me/theorems/125cb1d6-22e7-54d6-ae18-820f51df8e3e
-- title:
--   Dominant indices
-- statement:
--   The set of indices whose base has the dominant modulus.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:81

import Mathlib
import Definitions.hex_80.hex_98.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantModulus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def dominantIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus β


