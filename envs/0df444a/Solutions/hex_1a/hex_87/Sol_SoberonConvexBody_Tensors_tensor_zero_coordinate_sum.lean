-- Prove2me | solution 1 for SoberonConvexBody.Tensors.tensor_zero_coordinate_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:25.026217+00:00
-- url     : https://prove2.me/submissions/3a54e8e5-d11c-46a7-a988-0f6e863c8ea0

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Theorems.hex_88.hex_df.Thm_SoberonConvexBody_Tensors_tensor_zero_cubic_residual
import Theorems.hex_9b.hex_bc.Thm_SoberonConvexBody_Tensors_tensor_zero_quartic_residual

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) :
    q 1 0 + q 2 0 + q 3 0 =
      localV1 q * q 1 0 + localV2 q * q 2 0 + localV3 q * q 3 0 -
        tau * localW q := by
  have hQ := tensor_zero_cubic_residual tau q hz
  have hB := tensor_zero_quartic_residual tau q hz
  unfold localV1 localV2 localV3 localW
  linear_combination (-1 / 2 : Real) * hB + (q 0 0 / 4) * hQ
end SoberonConvexBody.Tensors
