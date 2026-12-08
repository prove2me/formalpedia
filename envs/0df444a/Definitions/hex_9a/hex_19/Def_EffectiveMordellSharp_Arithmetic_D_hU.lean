-- Prove2me | Definitions.hex_9a.hex_19.Def_EffectiveMordellSharp_Arithmetic_D_hU
-- name    : EffectiveMordellSharp_Arithmetic_D_hU
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:13.964772+00:00
-- url     : https://prove2.me/theorems/9a19e79a-d19c-59ba-a185-c62b0317bbf7
-- title:
--   Height sum of polynomial coefficients
-- statement:
--   For a polynomial over a number field, the sum of the absolute logarithmic heights of its coefficients.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:36

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.D
open NumberField Polynomial
variable {F : Type} [Field F] [NumberField F]

def hU (f : F[X]) : ℝ := ∑ i ∈ f.support, Common.AbcStatement.absoluteLogHeight (f.coeff i)


