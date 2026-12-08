-- Prove2me | Definitions.hex_97.hex_ae.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantDegree
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_dominantDegree
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:23.352342+00:00
-- url     : https://prove2.me/theorems/97ae8bb9-7621-52fa-befb-80d129cc7c30
-- title:
--   Dominant degree
-- statement:
--   The largest polynomial degree among the dominant indices.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:87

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

def dominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices β).sup fun i => (Q i).natDegree


