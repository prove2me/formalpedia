-- Prove2me | solution 1 for NRR.Geometry.continuous_planarPerimeter_scalePos_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:14:29.120071+00:00
-- url     : https://prove2.me/submissions/a6a5b456-690f-4a12-b943-5ed51c0a795b

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Theorems.hex_e3.hex_e0.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_scalePos
import Theorems.hex_1e.hex_fc.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_scalePos
import Theorems.hex_06.hex_e3.Thm_NRR_Geometry_planarPerimeter_scalePos
attribute [local simp] NRR.Geometry.planarPerimeter_scalePos



set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry
theorem _root_.solution
    (K : α → ConvexBody Plane)
    (hK : Continuous fun a => planarPerimeter (K a))
    (r : α → ℝ) (hr : ∀ a, 0 < r a) (hrc : Continuous r) :
    Continuous fun a => planarPerimeter ((K a).scalePos (r a) (hr a)) := by
  simp_rw [planarPerimeter_scalePos]
  exact hrc.mul hK
end NRR.Geometry
