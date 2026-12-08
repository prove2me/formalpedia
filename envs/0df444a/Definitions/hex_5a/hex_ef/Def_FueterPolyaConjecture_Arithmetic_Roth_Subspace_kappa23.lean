-- Prove2me | Definitions.hex_5a.hex_ef.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa23
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa23
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:28.755355+00:00
-- url     : https://prove2.me/theorems/5aef2318-cb4b-5e74-8682-d14015401c49
-- title:
--   Helper constant $\kappa_{23}$
-- statement:
--   A natural number function taking three constant functions and combining them with $\kappa_{15}$, $\kappa_5$ and $\kappa_{13}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:163

import Mathlib
import Definitions.hex_10.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa13
import Definitions.hex_63.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa23 (cI cN cP : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * (cI N q d t u + cN N q d t u + cP N q d t u + 1)


