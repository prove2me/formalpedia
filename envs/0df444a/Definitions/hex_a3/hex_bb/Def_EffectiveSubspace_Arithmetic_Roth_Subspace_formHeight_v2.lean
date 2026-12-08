-- Prove2me | Definitions.hex_a3.hex_bb.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_formHeight_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_formHeight_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:46.337487+00:00
-- url     : https://prove2.me/theorems/a3bba010-13c6-50a8-b6a9-5c3076bf5fee
-- title:
--   Height of a linear form
-- statement:
--   The affine height of the vector obtained by putting 1 in front of the coefficient vector.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:29

import Mathlib
import Definitions.hex_f4.hex_8d.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_affineHeight_v2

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

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)


