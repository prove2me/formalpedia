-- Prove2me | Definitions.hex_83.hex_07.Def_EffectiveMordellSharp_Arithmetic_D_hP
-- name    : EffectiveMordellSharp_Arithmetic_D_hP
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:14.316616+00:00
-- url     : https://prove2.me/theorems/830792df-90eb-551f-8d5d-c25c98726999
-- title:
--   Total logarithmic height of a polynomial
-- statement:
--   The sum of the absolute logarithmic heights of the coefficients of a polynomial.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:34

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

def hP {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, Common.AbcStatement.absoluteLogHeight (P.coeff m)


