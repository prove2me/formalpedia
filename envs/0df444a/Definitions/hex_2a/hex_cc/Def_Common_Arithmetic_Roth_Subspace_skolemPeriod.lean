-- Prove2me | Definitions.hex_2a.hex_cc.Def_Common_Arithmetic_Roth_Subspace_skolemPeriod
-- name    : Common_Arithmetic_Roth_Subspace_skolemPeriod
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:09.772463+00:00
-- url     : https://prove2.me/theorems/2acc50e3-2389-5841-95ae-d53a76eef5c5
-- title:
--   Skolem period
-- statement:
--   The factorial of the torsion bound of $N!$, a period attached to $N$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:37 (identical copy shared by SkolemPositivity.lean, SkolemProblem.lean)

import Mathlib
import Definitions.hex_e8.hex_67.Def_Common_Arithmetic_Roth_Subspace_torsionBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial


