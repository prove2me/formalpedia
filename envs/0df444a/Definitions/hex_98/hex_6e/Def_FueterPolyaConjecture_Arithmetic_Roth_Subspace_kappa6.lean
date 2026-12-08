-- Prove2me | Definitions.hex_98.hex_6e.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa6
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa6
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.766484+00:00
-- url     : https://prove2.me/theorems/986ef873-4ada-50b7-a129-a3fbf949a368
-- title:
--   Helper constant $\kappa_6$
-- statement:
--   A natural number function equal to $\lfloor\log_2(8(q+1)N)\rfloor+1$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:115

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1


