-- Prove2me | Definitions.hex_e2.hex_dd.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa8
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa8
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:20.533045+00:00
-- url     : https://prove2.me/theorems/e2dd5bd8-d5a7-5d95-bd3f-cd865f2b7ef2
-- title:
--   Helper constant $\kappa_8$
-- statement:
--   A natural number function of $N$ and $q$ built from $\kappa_6$ and $\kappa_7$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:119

import Mathlib
import Definitions.hex_e5.hex_06.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa8 (N q : ℕ) : ℕ := kappa6 N q + 2 * kappa7 N q + 4


