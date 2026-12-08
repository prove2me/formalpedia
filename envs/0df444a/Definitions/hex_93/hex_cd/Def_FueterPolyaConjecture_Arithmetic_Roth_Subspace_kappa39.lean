-- Prove2me | Definitions.hex_93.hex_cd.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa39
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa39
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:34.843489+00:00
-- url     : https://prove2.me/theorems/93cd21b3-527f-5f78-a070-8a5ff757c03c
-- title:
--   Helper constant $\kappa_{39}$
-- statement:
--   The constant $\kappa_{38}$ specialised using $\kappa_{37}$ and a zero function.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:235

import Mathlib
import Definitions.hex_cb.hex_67.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa37
import Definitions.hex_4b.hex_f5.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa38

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa39 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ C₇ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 heightThreshold C₃ Cₑ) C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t


