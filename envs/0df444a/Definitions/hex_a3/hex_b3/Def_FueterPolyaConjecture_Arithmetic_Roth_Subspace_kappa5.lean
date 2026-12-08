-- Prove2me | Definitions.hex_a3.hex_b3.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa5
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa5
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:32.007839+00:00
-- url     : https://prove2.me/theorems/a3b3fd85-e84a-5071-a132-d184eeae89f8
-- title:
--   Helper constant $\kappa_5$
-- statement:
--   The square of $\kappa_4(N,t)$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:113

import Mathlib
import Definitions.hex_6e.hex_bd.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa5 (N t : ℕ) : ℕ := kappa4 N t ^ 2


