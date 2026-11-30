-- Prove2me | solution 1 for SoberonConvexBody.Tensors.A_swap_12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:47.704502+00:00
-- url     : https://prove2.me/submissions/65197667-d6e1-4fa1-b247-bd954235f353

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (x y z : E4) :
    A tau x y z = A tau y x z := by
  unfold A A0 C mForm
  ring
end SoberonConvexBody.Tensors
