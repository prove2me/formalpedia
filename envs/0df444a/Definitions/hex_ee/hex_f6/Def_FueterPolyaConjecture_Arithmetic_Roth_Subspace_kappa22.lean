-- Prove2me | Definitions.hex_ee.hex_f6.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa22
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa22
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:31.269854+00:00
-- url     : https://prove2.me/theorems/eef68679-0444-501d-815a-9ce7dd119262
-- title:
--   Helper constant $\kappa_{22}$
-- statement:
--   The eighth power of a sum of many of the earlier constants plus 10.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:154

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa19
import Definitions.hex_36.hex_4d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa21

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa22 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
    kappa21 N q d t + kappa20 N q t + 10) ^ 8


