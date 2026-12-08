-- Prove2me | Definitions.hex_cb.hex_67.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa37
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa37
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.765751+00:00
-- url     : https://prove2.me/theorems/cb67c4b2-a753-59a9-844c-be93b3ece531
-- title:
--   Helper constant $\kappa_{37}$
-- statement:
--   A natural number function taking a height threshold and two constant functions, including a sum over $k<n$ of thresholds.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:221

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa37 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + Cₑ n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, heightThreshold (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)


