-- Prove2me | Definitions.hex_8b.hex_db.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa36
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa36
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.255172+00:00
-- url     : https://prove2.me/theorems/8bdbe359-402b-58a3-9f1a-620257cb2147
-- title:
--   Helper constant $\kappa_{36}$
-- statement:
--   A natural number function equal to $2d+2$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:215

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa36 (d : ℕ) : ℕ := 2 * d + 2


