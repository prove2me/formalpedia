-- Prove2me | Definitions.hex_95.hex_7a.Def_FueterPolyaConjecture_Arithmetic_kappa1
-- name    : FueterPolyaConjecture_Arithmetic_kappa1
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:21.500478+00:00
-- url     : https://prove2.me/theorems/957a3116-3fd8-5f7f-8be3-e73e9c3aac22
-- title:
--   Helper constant $\kappa_1$
-- statement:
--   A natural number function of $d$ and $k$ given by a polynomial formula.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:91

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic

def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5


