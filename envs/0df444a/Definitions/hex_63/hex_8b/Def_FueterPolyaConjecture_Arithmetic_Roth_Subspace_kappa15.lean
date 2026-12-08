-- Prove2me | Definitions.hex_63.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa15
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa15
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:03.39652+00:00
-- url     : https://prove2.me/theorems/638b3624-4735-5508-9b3b-5f989427be73
-- title:
--   Helper constant $\kappa_{15}$
-- statement:
--   A natural number function equal to $\kappa_9\cdot N\cdot\kappa_5$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:133

import Mathlib
import Definitions.hex_a3.hex_b3.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa5
import Definitions.hex_fc.hex_1d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa15 (N q t : ℕ) : ℕ := kappa9 N q t * N * kappa5 N t


