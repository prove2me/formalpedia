-- Prove2me | Definitions.hex_49.hex_eb.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemBound_explicit
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_skolemBound_explicit
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:25.386504+00:00
-- url     : https://prove2.me/theorems/49eb38d1-c09b-5e51-b97b-82da040f5572
-- title:
--   Explicit Skolem bound holds
-- statement:
--   The statement that the explicit bound function is a valid Skolem bound.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:102

import Mathlib
import Definitions.hex_c8.hex_e0.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemBound
import Definitions.hex_6b.hex_2c.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemExplicit_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def skolemBound_explicit : Prop := SkolemBound skolemExplicit


