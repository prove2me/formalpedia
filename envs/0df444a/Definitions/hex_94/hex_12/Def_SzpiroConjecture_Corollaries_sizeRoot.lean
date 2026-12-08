-- Prove2me | Definitions.hex_94.hex_12.Def_SzpiroConjecture_Corollaries_sizeRoot
-- name    : SzpiroConjecture_Corollaries_sizeRoot
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:42.456925+00:00
-- url     : https://prove2.me/theorems/9412b358-3fb4-5870-8479-5fc9203acb3f
-- title:
--   Size root bound
-- statement:
--   A real expression $6\,(K(36N)^{1+\varepsilon})^{1/(2(1-5\varepsilon))}$ in $\varepsilon$, $K$ and the conductor $N$.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:170

import Mathlib
import Definitions.hex_e6.hex_17.Def_Common_Corollaries_SzpiroFieldSharpWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries
open Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))


