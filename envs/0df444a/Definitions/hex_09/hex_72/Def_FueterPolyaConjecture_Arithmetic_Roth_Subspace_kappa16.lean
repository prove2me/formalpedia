-- Prove2me | Definitions.hex_09.hex_72.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa16
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa16
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:55.161595+00:00
-- url     : https://prove2.me/theorems/0972517e-081c-52a9-bea9-0d77b6f6e90e
-- title:
--   Helper constant $\kappa_{16}$
-- statement:
--   The constant $\kappa_2$ applied to $\kappa_{10}$ and $\kappa_{14}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:135

import Mathlib
import Definitions.hex_d9.hex_53.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa14
import Definitions.hex_e8.hex_92.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa16 (N q d t : ℕ) : ℕ := kappa2 (kappa10 N q t) (kappa14 N q d t)


