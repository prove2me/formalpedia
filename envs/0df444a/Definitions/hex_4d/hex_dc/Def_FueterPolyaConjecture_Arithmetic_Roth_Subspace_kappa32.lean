-- Prove2me | Definitions.hex_4d.hex_dc.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa32
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa32
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.279588+00:00
-- url     : https://prove2.me/theorems/4ddcb327-0bfa-5ddb-86b7-7819ec541cd0
-- title:
--   Helper constant $\kappa_{32}$
-- statement:
--   A natural number function equal to $2d(d+1)$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:206

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa32 (d : ℕ) : ℕ := 2 * d * (d + 1)


