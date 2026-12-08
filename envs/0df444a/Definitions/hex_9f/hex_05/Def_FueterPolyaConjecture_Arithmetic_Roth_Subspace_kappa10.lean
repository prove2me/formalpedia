-- Prove2me | Definitions.hex_9f.hex_05.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa10
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa10
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:11.82493+00:00
-- url     : https://prove2.me/theorems/9f05c645-98f9-53e6-8173-88a6103ca82d
-- title:
--   Helper constant $\kappa_{10}$
-- statement:
--   A natural number function defined by a power of 4 minus 1, built from $\kappa_9$ and $\kappa_6$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:123

import Mathlib
import Definitions.hex_fc.hex_1d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa10 (N q t : ℕ) : ℕ := 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) - 1


