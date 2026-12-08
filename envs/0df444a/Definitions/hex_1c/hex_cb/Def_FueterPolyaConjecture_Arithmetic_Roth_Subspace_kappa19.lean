-- Prove2me | Definitions.hex_1c.hex_cb.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa19
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa19
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:00:49.094289+00:00
-- url     : https://prove2.me/theorems/1ccb2608-ccb2-5b6e-8501-1e4517e33549
-- title:
--   Helper constant $\kappa_{19}$
-- statement:
--   A natural number function built from $\kappa_{18}$ at $j-1$, $\kappa_{16}$ and $\kappa_{17}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:147

import Mathlib
import Definitions.hex_1f.hex_d1.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa19 (N q d t u j : ℕ) : ℕ := 4 * (kappa18 N q d t u (j - 1) + kappa16 N q d t) + 2 + kappa17 N q d t u


