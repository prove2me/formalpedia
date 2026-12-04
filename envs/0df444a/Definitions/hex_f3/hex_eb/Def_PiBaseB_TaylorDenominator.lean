-- Prove2me | Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
-- name    : PiBaseB_TaylorDenominator
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:00:35.709479+00:00
-- url     : https://prove2.me/theorems/f3ebb9de-8eee-56cb-8813-1f8347f508dc
-- title:
--   Constant in the Taylor denominator estimate
-- statement:
--   The constant $4\log 2$ controls the exponential cost of clearing the denominators in the Taylor expansion.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchTaylorDenominator.lean

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.TaylorDenominator

/-- The uniform constant in the manuscript's Taylor denominator estimate. -/
noncomputable def logConstant : ℝ := 4 * Real.log 2

end PiNormality.TaylorDenominator


