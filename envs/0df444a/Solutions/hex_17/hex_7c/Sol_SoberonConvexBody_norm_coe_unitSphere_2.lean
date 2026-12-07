-- Prove2me | solution 2 for SoberonConvexBody.norm_coe_unitSphere
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:20.737023+00:00
-- url     : https://prove2.me/submissions/4e8b5d9b-ac19-48c4-87c6-a63e2d19a567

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
theorem solution
    (u : Metric.sphere (0 : E4) 1) : ‖(u : E4)‖ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
