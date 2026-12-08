-- Prove2me | Definitions.hex_00.hex_5f.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa41
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa41
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:09:31.903473+00:00
-- url     : https://prove2.me/theorems/005f2247-2dec-5335-83b8-257101346a87
-- title:
--   Helper constant $\kappa_{41}$
-- statement:
--   A function of five naturals obtained by composing $\kappa_{30}$, $\kappa_{29}$, $\kappa_{31}$, the block size and $\kappa_{28}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:251

import Mathlib
import Definitions.hex_73.hex_c8.Def_Common_Arithmetic_BoundConstants_constantZero
import Definitions.hex_6b.hex_fc.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa28
import Definitions.hex_f1.hex_6c.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa29
import Definitions.hex_20.hex_a9.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa30
import Definitions.hex_58.hex_e7.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa31

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa41 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 Common.Arithmetic.BoundConstants.constantZero blockSize) kappa28)


