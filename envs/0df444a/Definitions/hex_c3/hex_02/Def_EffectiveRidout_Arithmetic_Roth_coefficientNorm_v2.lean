-- Prove2me | Definitions.hex_c3.hex_02.Def_EffectiveRidout_Arithmetic_Roth_coefficientNorm_v2
-- name    : EffectiveRidout_Arithmetic_Roth_coefficientNorm_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:13.273881+00:00
-- url     : https://prove2.me/theorems/c302cd6d-51cf-5fe1-af37-1cf101d4a19d
-- title:
--   Sum of absolute coefficients
-- statement:
--   The sum of the absolute values of the coefficients of an integer polynomial.
-- source:
--   alpo.ge/statements_only, EffectiveRidout.lean:16

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRidout
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|


