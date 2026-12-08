-- Prove2me | Definitions.hex_31.hex_65.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa26
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa26
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:40.429878+00:00
-- url     : https://prove2.me/theorems/31654b05-b7df-589e-bd52-42322a4f6d60
-- title:
--   Helper constant $\kappa_{26}$
-- statement:
--   A natural number function built from $\kappa_3$, $\kappa_5$, $\kappa_{15}$ and $\kappa_{20}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:170

import Mathlib
import Definitions.hex_63.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa15
import Definitions.hex_01.hex_ee.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa20
import Definitions.hex_b0.hex_64.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d * (2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20 N q t * d +
    kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d) + N + 1


