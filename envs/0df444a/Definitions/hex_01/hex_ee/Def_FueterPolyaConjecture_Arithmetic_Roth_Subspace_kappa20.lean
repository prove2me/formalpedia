-- Prove2me | Definitions.hex_01.hex_ee.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa20
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa20
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:15.628884+00:00
-- url     : https://prove2.me/theorems/01eed8d8-3be8-5214-bd4d-adca9110333a
-- title:
--   Helper constant $\kappa_{20}$
-- statement:
--   A natural number function equal to $q(\kappa_5+1)^N$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:149

import Mathlib
import Definitions.hex_a3.hex_b3.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa20 (N q t : ℕ) : ℕ := q * (kappa5 N t + 1) ^ N


