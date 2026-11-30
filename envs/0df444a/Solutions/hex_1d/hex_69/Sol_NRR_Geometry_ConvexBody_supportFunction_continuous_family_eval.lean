-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_continuous_family_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:38.864928+00:00
-- url     : https://prove2.me/submissions/354d1672-9c23-45d6-9fa4-0d9cc7b4ab24

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {K : α → ConvexBody E} (hK : SupportFunctionContinuousFamily K) :
    Continuous fun p : α × E => supportFunction (K p.1) p.2 :=
  hK
end NRR.Geometry.ConvexBody
