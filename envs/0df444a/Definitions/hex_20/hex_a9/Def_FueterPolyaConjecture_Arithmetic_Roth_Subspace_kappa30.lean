-- Prove2me | Definitions.hex_20.hex_a9.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa30
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa30
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:26.439952+00:00
-- url     : https://prove2.me/theorems/20a9f0af-0960-5844-8a44-026e10cd307a
-- title:
--   Helper constant $\kappa_{30}$
-- statement:
--   A natural number function adding a height threshold to $u+1$ and $6d^2N^2$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:193

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa30 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  heightThreshold N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2


