-- Prove2me | solution 1 for NRR.Geometry.planarPerimeter_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:04:23.829251+00:00
-- url     : https://prove2.me/submissions/22fca4ef-e357-477d-8426-02da1e96178e

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Theorems.hex_68.hex_70.Thm_NRR_Geometry_planarPerimeter_def
import Theorems.hex_28.hex_aa.Thm_NRR_Geometry_ConvexBody_widthFunction_nonneg


set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    (K : ConvexBody Plane) :
    0 ≤ planarPerimeter K := by
  rw [planarPerimeter_def]
  apply mul_nonneg
  · norm_num
  · apply intervalIntegral.integral_nonneg
    · positivity
    · intro θ _
      exact widthFunction_nonneg K (circleVec θ)
end NRR.Geometry
