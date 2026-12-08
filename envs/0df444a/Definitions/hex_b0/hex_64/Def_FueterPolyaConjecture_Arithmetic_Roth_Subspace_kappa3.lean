-- Prove2me | Definitions.hex_b0.hex_64.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa3
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa3
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.316577+00:00
-- url     : https://prove2.me/theorems/b064053a-3c64-592d-8644-5b0725998141
-- title:
--   Helper constant $\kappa_3$
-- statement:
--   A natural number function of $d$ equal to $16(d+1)^2$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:105

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2


