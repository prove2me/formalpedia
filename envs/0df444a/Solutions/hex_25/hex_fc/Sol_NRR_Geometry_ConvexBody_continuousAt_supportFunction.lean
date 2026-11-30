-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuousAt_supportFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:02:02.490896+00:00
-- url     : https://prove2.me/submissions/0b1fb0c3-9e72-4222-a95f-6a39a167d1c9

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Theorems.hex_e7.hex_d9.Thm_NRR_Geometry_ConvexBody_continuous_supportFunction

set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (u : E) :
    ContinuousAt (fun v : E => supportFunction K v) u :=
  K.continuous_supportFunction.continuousAt
end NRR.Geometry.ConvexBody
