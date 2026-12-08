-- Prove2me | Definitions.hex_4b.hex_f5.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa38
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa38
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.777942+00:00
-- url     : https://prove2.me/theorems/4bf5302e-0387-5396-a298-52e0fe1a1619
-- title:
--   Helper constant $\kappa_{38}$
-- statement:
--   A natural number function combining several constant functions and a function $G$ in a long product formula.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:225

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + Cₚ d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)


