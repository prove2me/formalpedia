-- Prove2me | Definitions.hex_6c.hex_60.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemDecidable_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_SkolemDecidable_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:36.330542+00:00
-- url     : https://prove2.me/theorems/6c603da3-2807-5acd-b90c-c3d3e535a605
-- title:
--   Skolem problem is decidable
-- statement:
--   States that deciding whether an integer linear recurrence given by lists ever takes the value zero is a computable predicate.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:33

import Mathlib
import Definitions.hex_f2.hex_20.Def_SkolemProblem_Arithmetic_Roth_Subspace_recSeqList_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def SkolemDecidable : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0


