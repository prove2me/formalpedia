-- Prove2me | Definitions.hex_aa.hex_ce.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_subspaceConstant
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_subspaceConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:11:55.523642+00:00
-- url     : https://prove2.me/theorems/aace9fe9-4240-5e77-ba1b-e4977961e943
-- title:
--   Explicit subspace constant
-- statement:
--   A function of three naturals obtained by feeding $\kappa_{39}$ and the helper constants $\kappa_{41}$, $\kappa_{34}$, $\kappa_{33}$, $\kappa_{32}$, $\kappa_{35}$, $\kappa_{36}$ into $\kappa_{40}$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:257

import Mathlib
import Definitions.hex_4d.hex_dc.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa32
import Definitions.hex_5a.hex_6d.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa33
import Definitions.hex_f8.hex_44.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa34
import Definitions.hex_ff.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa35
import Definitions.hex_8b.hex_db.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa36
import Definitions.hex_93.hex_cd.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa39
import Definitions.hex_f1.hex_ed.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa40
import Definitions.hex_00.hex_5f.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa41

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Deduction.RationalValues

open Arithmetic.Roth.Subspace in
def subspaceConstant : ℕ → ℕ → ℕ → ℕ :=
  kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)


