-- Prove2me | Definitions.hex_58.hex_e7.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa31
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa31
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:32.993748+00:00
-- url     : https://prove2.me/theorems/58e7376d-51ed-5e58-8a20-8791b9c26bf4
-- title:
--   Helper constant $\kappa_{31}$
-- statement:
--   A natural number function built from a function $B$ and the block size at $k$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:200

import Mathlib
import Definitions.hex_ef.hex_89.Def_FueterPolyaConjecture_Arithmetic_blockSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)


