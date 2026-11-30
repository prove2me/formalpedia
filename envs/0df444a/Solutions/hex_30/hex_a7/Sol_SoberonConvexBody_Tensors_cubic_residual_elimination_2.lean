-- Prove2me | solution 2 for SoberonConvexBody.Tensors.cubic_residual_elimination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:11.224136+00:00
-- url     : https://prove2.me/submissions/eb7fa166-ce72-46f2-8db7-eda86e16b942

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (a b c d m01 m02 m03 m12 m13 m23 : Real) :
    a * (b * m23 + c * m13 + d * m12) =
      b * (a * m23 + c * m03 + d * m02) +
      c * (a * m13 + b * m03 + d * m01) +
      d * (a * m12 + b * m02 + c * m01) -
      2 * (b * c * m03 + b * d * m02 + c * d * m01) := by
  ring
end SoberonConvexBody.Tensors
