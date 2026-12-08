-- Prove2me | Definitions.hex_5a.hex_6d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa33
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa33
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:26.208914+00:00
-- url     : https://prove2.me/theorems/5a6d4a8c-6331-5c8f-aaa2-88fe04930a88
-- title:
--   Helper constant $\kappa_{33}$
-- statement:
--   A function of three naturals built from a function $C$, equal to $2^n n+n^2+nC(d)$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:208

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa33 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d


