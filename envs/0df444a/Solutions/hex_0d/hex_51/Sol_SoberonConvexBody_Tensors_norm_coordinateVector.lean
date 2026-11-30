-- Prove2me | solution 1 for SoberonConvexBody.Tensors.norm_coordinateVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:43.379118+00:00
-- url     : https://prove2.me/submissions/de269573-0b33-438e-8e5d-602284b30a81

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_7c.hex_f9.Thm_SoberonConvexBody_Tensors_isONFrame_coordinateVector
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (i : Fin 4) : ‖coordinateVector i‖ = 1 :=
  isONFrame_coordinateVector.norm_eq_one i
end SoberonConvexBody.Tensors
