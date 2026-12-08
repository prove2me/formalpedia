-- Prove2me | Definitions.hex_eb.hex_c5.Def_SzpiroConjectureSharp_Corollaries_sizeRoot
-- name    : SzpiroConjectureSharp_Corollaries_sizeRoot
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:41.511433+00:00
-- url     : https://prove2.me/theorems/ebc5b473-b3a3-5f8c-9d2b-21b735cfc022
-- title:
--   Size root bound (sharp version)
-- statement:
--   A real expression $6\,(K(36N)^{1+\varepsilon})^{1/(2(1-5\varepsilon))}$ in $\varepsilon$, $K$ and the conductor $N$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:211

import Mathlib
import Definitions.hex_e6.hex_17.Def_Common_Corollaries_SzpiroFieldSharpWith
import Definitions.hex_ff.hex_9c.Def_SzpiroConjectureSharp_Corollaries_twoCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))


