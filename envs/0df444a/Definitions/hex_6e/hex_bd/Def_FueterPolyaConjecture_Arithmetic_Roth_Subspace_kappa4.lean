-- Prove2me | Definitions.hex_6e.hex_bd.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa4
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa4
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:24.576295+00:00
-- url     : https://prove2.me/theorems/6ebd9dd0-2173-5959-b96a-576360dd0c5c
-- title:
--   Helper constant $\kappa_4$
-- statement:
--   A natural number function of $N$ and $t$ equal to $24N(N+1)(t+1)$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:111

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)


