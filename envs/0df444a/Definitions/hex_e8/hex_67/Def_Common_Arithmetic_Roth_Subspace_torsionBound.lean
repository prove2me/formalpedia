-- Prove2me | Definitions.hex_e8.hex_67.Def_Common_Arithmetic_Roth_Subspace_torsionBound
-- name    : Common_Arithmetic_Roth_Subspace_torsionBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:16.258486+00:00
-- url     : https://prove2.me/theorems/e8670b46-02d1-50a0-9bc1-585c85497ced
-- title:
--   Torsion bound
-- statement:
--   The natural number $(2d)^{d+1}$ for a given $d$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:22 (identical copy shared by SkolemPositivity.lean, SkolemProblem.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)


