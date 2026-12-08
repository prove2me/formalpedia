-- Prove2me | Definitions.hex_f1.hex_ed.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa40
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa40
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:27.185466+00:00
-- url     : https://prove2.me/theorems/f1edcbb7-4104-54ad-9ea6-830c3773145a
-- title:
--   Helper constant $\kappa_{40}$
-- statement:
--   A natural number function of $n,d,t$ built from a function $A$ plus $2n^2$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:242

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n


