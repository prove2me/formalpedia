-- Prove2me | Definitions.hex_f1.hex_6c.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa29
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa29
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:05:44.816486+00:00
-- url     : https://prove2.me/theorems/f16c7744-025d-5f37-bc5e-a5cadf606444
-- title:
--   Helper constant $\kappa_{29}$
-- statement:
--   A natural number function taking a function $B$ and a function $c_F$, built from $B$ at $5\kappa_{22}^2$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:186

import Mathlib
import Definitions.hex_ee.hex_f6.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)


