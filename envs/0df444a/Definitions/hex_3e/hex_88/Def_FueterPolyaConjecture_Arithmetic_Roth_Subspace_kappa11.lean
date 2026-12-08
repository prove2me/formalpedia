-- Prove2me | Definitions.hex_3e.hex_88.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa11
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa11
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:57.812671+00:00
-- url     : https://prove2.me/theorems/3e880b53-6911-5d34-95d7-a205d41eac9c
-- title:
--   Helper constant $\kappa_{11}$
-- statement:
--   A natural number function of $N,q,d,t$ built from $\kappa_9$ and $\kappa_8$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:125

import Mathlib
import Definitions.hex_fc.hex_1d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) + 1


