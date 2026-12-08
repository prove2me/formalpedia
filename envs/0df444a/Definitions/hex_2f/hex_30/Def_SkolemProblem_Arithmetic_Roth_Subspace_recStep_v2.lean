-- Prove2me | Definitions.hex_2f.hex_30.Def_SkolemProblem_Arithmetic_Roth_Subspace_recStep_v2
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_recStep_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:13.465481+00:00
-- url     : https://prove2.me/theorems/2f30f1e5-2361-54fe-bdad-358cb346ab5e
-- title:
--   One step of an integer linear recurrence
-- statement:
--   Shifts an integer vector of length $N$ by one place and appends a new last entry given by a coefficient-weighted sum of the reversed vector.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:20

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)


