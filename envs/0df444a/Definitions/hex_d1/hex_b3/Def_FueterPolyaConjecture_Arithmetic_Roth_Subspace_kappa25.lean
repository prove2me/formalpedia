-- Prove2me | Definitions.hex_d1.hex_b3.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa25
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa25
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:23.703907+00:00
-- url     : https://prove2.me/theorems/d1b3de4a-d2ec-59aa-98f8-e3873b94cf34
-- title:
--   Helper constant $\kappa_{25}$
-- statement:
--   A natural number function built from $\kappa_{13}$ and $\kappa_{24}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:168

import Mathlib
import Definitions.hex_10.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa13
import Definitions.hex_cc.hex_a9.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa24

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa25 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (kappa13 N q d t + 1) * kappa24 N d


