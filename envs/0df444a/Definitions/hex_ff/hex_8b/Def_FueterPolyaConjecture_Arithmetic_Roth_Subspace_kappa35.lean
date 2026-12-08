-- Prove2me | Definitions.hex_ff.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa35
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa35
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.621251+00:00
-- url     : https://prove2.me/theorems/ff8b9ef6-ff08-52af-855b-a9b4471b6cf1
-- title:
--   Helper constant $\kappa_{35}$
-- statement:
--   A natural number function built from a function $C_3$ and a power formula in $n$ and $R$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:212

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa35 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3


