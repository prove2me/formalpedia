-- Prove2me | Definitions.hex_fc.hex_1d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa9
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa9
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:53.795369+00:00
-- url     : https://prove2.me/theorems/fc1d7e8e-da4e-5fa7-9085-1b8e27fc8c2f
-- title:
--   Helper constant $\kappa_9$
-- statement:
--   A natural number function equal to $16N\kappa_8(t+1)$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:121

import Mathlib
import Definitions.hex_e2.hex_dd.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa9 (N q t : ℕ) : ℕ := 16 * N * kappa8 N q * (t + 1)


