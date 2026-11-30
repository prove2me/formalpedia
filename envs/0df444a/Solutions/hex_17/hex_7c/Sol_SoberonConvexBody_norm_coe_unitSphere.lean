-- Prove2me | solution 1 for SoberonConvexBody.norm_coe_unitSphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:37.692775+00:00
-- url     : https://prove2.me/submissions/291a5682-063a-40d0-a820-d62b24d7e56f

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (u : Metric.sphere (0 : E4) 1) : ‖(u : E4)‖ = 1 := by
  exact SphereGeometry.norm_coe u
end SoberonConvexBody
