-- Prove2me | Definitions.hex_be.hex_c6.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa12
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa12
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:00.343399+00:00
-- url     : https://prove2.me/theorems/bec6d484-c858-5ac7-b94d-e5326c2a6920
-- title:
--   Helper constant $\kappa_{12}$
-- statement:
--   A natural number function of $N,q,d,t$ built from $\kappa_{10}$, $\kappa_5$ and $\kappa_{11}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:127

import Mathlib
import Definitions.hex_9f.hex_05.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa10
import Definitions.hex_3e.hex_88.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa11
import Definitions.hex_a3.hex_b3.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa12 (N q d t : ℕ) : ℕ := (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) + 8 * kappa11 N q d t + 5


