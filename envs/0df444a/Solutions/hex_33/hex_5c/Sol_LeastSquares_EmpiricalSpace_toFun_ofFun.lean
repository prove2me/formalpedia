-- Prove2me | solution 1 for LeastSquares.EmpiricalSpace.toFun_ofFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:50.726198+00:00
-- url     : https://prove2.me/submissions/6c6cdacc-2a0f-49fe-b99f-f04091dd2969

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
open LeastSquares.EmpiricalSpace
namespace LeastSquares.EmpiricalSpace
theorem _root_.solution (n : ℕ) (v : Fin n → ℝ) : toFun n (ofFun n v) = v := rfl
end LeastSquares.EmpiricalSpace
