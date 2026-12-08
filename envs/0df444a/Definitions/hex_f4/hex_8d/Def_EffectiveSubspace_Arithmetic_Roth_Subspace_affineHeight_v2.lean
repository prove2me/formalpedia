-- Prove2me | Definitions.hex_f4.hex_8d.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_affineHeight_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_affineHeight_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:14.765566+00:00
-- url     : https://prove2.me/theorems/f48d5a18-14f4-5fe7-95c8-a4b4ac138f72
-- title:
--   Affine height of a vector
-- statement:
--   The log of the relative height divided by the degree of the number field.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:27

import Mathlib
import Definitions.hex_4b.hex_8d.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_relativeLogHeight_v2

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

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)


