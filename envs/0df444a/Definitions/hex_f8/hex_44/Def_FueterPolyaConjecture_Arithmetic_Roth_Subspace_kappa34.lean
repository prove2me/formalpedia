-- Prove2me | Definitions.hex_f8.hex_44.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa34
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa34
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:26.733148+00:00
-- url     : https://prove2.me/theorems/f844b1f1-2e55-5cad-97ab-0c1482895326
-- title:
--   Helper constant $\kappa_{34}$
-- statement:
--   A natural number function equal to $6(n+1)^2(d+1)^2(R^n+d+2)$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:210

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa34 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))


