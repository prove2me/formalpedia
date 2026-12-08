-- Prove2me | Definitions.hex_e5.hex_06.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa7
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa7
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:34.049484+00:00
-- url     : https://prove2.me/theorems/e506a16d-2825-5780-8a41-e95ba7985ff9
-- title:
--   Helper constant $\kappa_7$
-- statement:
--   A natural number function of $N$ and $q$ built from $\kappa_6$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:117

import Mathlib
import Definitions.hex_98.hex_6e.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa7 (N q : ℕ) : ℕ := N + (kappa6 N q + 1) * N + kappa6 N q


