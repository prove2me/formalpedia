-- Prove2me | Definitions.hex_d9.hex_53.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa14
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa14
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:43.484115+00:00
-- url     : https://prove2.me/theorems/d9535f5b-0adb-5811-8015-c67c2a403bcd
-- title:
--   Helper constant $\kappa_{14}$
-- statement:
--   A natural number function equal to $N(\kappa_9+\kappa_8)\kappa_{12}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:131

import Mathlib
import Definitions.hex_be.hex_c6.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa14 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t


