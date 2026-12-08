-- Prove2me | Definitions.hex_1f.hex_d1.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa18
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa18
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:26.206849+00:00
-- url     : https://prove2.me/theorems/1fd17969-9124-5e66-b0e1-83dd11db1aa9
-- title:
--   Recursive helper constant $\kappa_{18}$
-- statement:
--   A natural number function defined by recursion on $j$, with base values $0$ and $d\kappa_{16}$ and a step using $\kappa_{16}$ and $\kappa_{17}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:141

import Mathlib
import Definitions.hex_1a.hex_01.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16 N q d t
  | j + 2 => kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)


