-- Prove2me | Definitions.hex_6b.hex_fc.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa28
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa28
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:37.939102+00:00
-- url     : https://prove2.me/theorems/6bfca5ad-6caf-53fe-8e02-cd021cf56376
-- title:
--   Helper constant $\kappa_{28}$
-- statement:
--   The constant $\kappa_{23}$ applied to $\kappa_{25}$, $\kappa_{26}$ and $\kappa_{27}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:180

import Mathlib
import Definitions.hex_5a.hex_ef.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa23
import Definitions.hex_d1.hex_b3.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa25
import Definitions.hex_31.hex_65.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa26
import Definitions.hex_39.hex_21.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa27

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27


