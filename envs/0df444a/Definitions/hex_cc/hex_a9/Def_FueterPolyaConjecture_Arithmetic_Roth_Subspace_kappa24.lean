-- Prove2me | Definitions.hex_cc.hex_a9.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa24
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa24
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:26.184119+00:00
-- url     : https://prove2.me/theorems/cca9a54f-1c3d-51ca-b537-61f8e7c7b992
-- title:
--   Helper constant $\kappa_{24}$
-- statement:
--   A natural number function of $N$ and $d$ given by a polynomial formula.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:166

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa24 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3


