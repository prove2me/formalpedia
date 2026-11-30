-- Prove2me | solution 1 for NRR.Geometry.intervalIntegrable_comp_circleVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:00:02.502981+00:00
-- url     : https://prove2.me/submissions/d3bf520a-7cb9-4f6d-b28a-cd2e3be6791e

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Theorems.hex_93.hex_a7.Thm_NRR_Geometry_continuous_circleVec

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory
namespace NRR.Geometry
theorem _root_.solution
    {f : Plane → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun θ : ℝ => f (circleVec θ))
      volume 0 (2 * Real.pi) :=
  (hf.comp continuous_circleVec).intervalIntegrable 0 (2 * Real.pi)
end NRR.Geometry
