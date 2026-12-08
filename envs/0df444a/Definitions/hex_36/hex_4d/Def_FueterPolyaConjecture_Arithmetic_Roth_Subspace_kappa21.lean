-- Prove2me | Definitions.hex_36.hex_4d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa21
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa21
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:29.658545+00:00
-- url     : https://prove2.me/theorems/364d016a-b082-575c-b2bc-e7880c310af2
-- title:
--   Helper constant $\kappa_{21}$
-- statement:
--   A natural number function built from $\kappa_{11}$, $\kappa_{13}$, $\kappa_{15}$ and $\kappa_{20}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:151

import Mathlib
import Definitions.hex_3e.hex_88.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa11
import Definitions.hex_10.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa13
import Definitions.hex_63.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa15
import Definitions.hex_01.hex_ee.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa20

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa21 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * kappa13 N q d t + 4 * kappa11 N q d t + kappa15 N q t * kappa20 N q t * (8 * d * N + 8) + 4 * N + 4


