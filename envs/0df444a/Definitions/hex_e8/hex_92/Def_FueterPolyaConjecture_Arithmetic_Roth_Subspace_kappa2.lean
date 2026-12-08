-- Prove2me | Definitions.hex_e8.hex_92.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa2
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:24.956478+00:00
-- url     : https://prove2.me/theorems/e892df0f-41ef-55f8-aa52-8e8fb2a8fcfc
-- title:
--   Helper constant $\kappa_2$
-- statement:
--   A natural number function of $m$ and $D_s$ given by an explicit power formula.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:99

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa2 (m Ds : ℕ) : ℕ := (2 * Ds + 2) ^ 4 ^ m + (m + 1) * Ds


