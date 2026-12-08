-- Prove2me | Definitions.hex_39.hex_21.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa27
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa27
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.723219+00:00
-- url     : https://prove2.me/theorems/3921e138-b2e9-5d55-88a4-715eb03dd706
-- title:
--   Helper constant $\kappa_{27}$
-- statement:
--   A natural number function involving $2N!$ and a polynomial term.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:174

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa27 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N


