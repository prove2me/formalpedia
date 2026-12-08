-- Prove2me | Definitions.hex_67.hex_13.Def_SkolemProblem_Arithmetic_Roth_Subspace_computable_skolemExplicit_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_computable_skolemExplicit_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:11.64839+00:00
-- url     : https://prove2.me/theorems/6713ecb1-3733-50aa-a83d-ea51b410d859
-- title:
--   Explicit Skolem bound is computable
-- statement:
--   The statement that the explicit bound function is a computable function of two arguments.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:108

import Mathlib
import Definitions.hex_6b.hex_2c.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemExplicit_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def computable_skolemExplicit : Prop := Computable₂ skolemExplicit


