-- Prove2me | Definitions.hex_98.hex_ce.Def_SkolemProblem_Arithmetic_Roth_Subspace_positivity_explicit
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_positivity_explicit
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:24.155378+00:00
-- url     : https://prove2.me/theorems/98ce5ea3-abb0-531a-a307-3c5dd0ef802f
-- title:
--   Explicit positivity bounds hold
-- statement:
--   States that the explicit function works both as a threshold for eventual nonnegativity and as a finite-check bound.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:168

import Mathlib
import Definitions.hex_30.hex_03.Def_SkolemProblem_Arithmetic_Roth_Subspace_PositivityFiniteWith_v2
import Definitions.hex_d7.hex_f2.Def_SkolemProblem_Arithmetic_Roth_Subspace_PositivityThresholdWith_v2
import Definitions.hex_a9.hex_e0.Def_SkolemProblem_Arithmetic_Roth_Subspace_signsExplicit_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def positivity_explicit : Prop := PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit


