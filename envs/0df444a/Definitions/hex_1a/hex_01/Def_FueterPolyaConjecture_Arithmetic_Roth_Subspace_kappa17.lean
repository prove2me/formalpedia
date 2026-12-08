-- Prove2me | Definitions.hex_1a.hex_01.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa17
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa17
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:06.106589+00:00
-- url     : https://prove2.me/theorems/1a01dc0b-87df-5fec-b16a-eb7ba93b241c
-- title:
--   Helper constant $\kappa_{17}$
-- statement:
--   A natural number function of $N,q,d,t,u$ built from $\kappa_{11}$, $\kappa_{12}$, $\kappa_{13}$ and $\kappa_{16}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:137

import Mathlib
import Definitions.hex_10.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa13
import Definitions.hex_09.hex_72.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa17 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
    2 * kappa16 N q d t * N)


