-- Prove2me | Definitions.hex_f2.hex_20.Def_SkolemProblem_Arithmetic_Roth_Subspace_recSeqList_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_recSeqList_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:53.628179+00:00
-- url     : https://prove2.me/theorems/f2206c95-feaf-5ee8-a943-01ff779d01f1
-- title:
--   Recurrence sequence from lists
-- statement:
--   Recurrence sequence defined from a coefficient list and an initial-value list, padding the initial values with zeros.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:30

import Mathlib
import Definitions.hex_d0.hex_9e.Def_SkolemProblem_Arithmetic_Roth_Subspace_recSeq_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k


