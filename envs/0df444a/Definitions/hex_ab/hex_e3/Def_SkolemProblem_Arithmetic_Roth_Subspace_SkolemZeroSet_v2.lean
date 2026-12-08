-- Prove2me | Definitions.hex_ab.hex_e3.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemZeroSet_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_SkolemZeroSet_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:21.181076+00:00
-- url     : https://prove2.me/theorems/abe3a554-3fc1-5623-8909-7421a9669bae
-- title:
--   Computable description of recurrence zero set
-- statement:
--   States that the zero set of any such recurrence is computably described by a finite list of indices together with finitely many arithmetic progressions.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:35

import Mathlib
import Definitions.hex_f2.hex_20.Def_SkolemProblem_Arithmetic_Roth_Subspace_recSeqList_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ progression ∈ (Z p).2, progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2


