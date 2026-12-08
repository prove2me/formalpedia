-- Prove2me | Definitions.hex_2b.hex_ee.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_listHeight_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_listHeight_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:10.331963+00:00
-- url     : https://prove2.me/theorems/2beea00a-9650-5357-b4c2-7c6772262feb
-- title:
--   Height of a list of linear forms
-- statement:
--   The largest height among a finite list of linear forms.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:31

import Mathlib
import Definitions.hex_a3.hex_bb.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_formHeight_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveSubspace
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)


