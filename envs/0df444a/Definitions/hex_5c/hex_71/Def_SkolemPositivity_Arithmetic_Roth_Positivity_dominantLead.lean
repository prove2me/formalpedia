-- Prove2me | Definitions.hex_5c.hex_71.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantLead
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_dominantLead
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:44.313558+00:00
-- url     : https://prove2.me/theorems/5c71cf02-2802-511f-ab53-edffe66fa724
-- title:
--   Dominant leading term
-- statement:
--   The real part of the sum over dominant indices of the top coefficient times the $m$-th power of the base.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:90

import Mathlib
import Definitions.hex_97.hex_ae.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def dominantLead {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m).re


