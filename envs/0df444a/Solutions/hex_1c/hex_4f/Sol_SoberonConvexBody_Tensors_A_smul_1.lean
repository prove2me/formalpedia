-- Prove2me | solution 1 for SoberonConvexBody.Tensors.A_smul_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:51.389188+00:00
-- url     : https://prove2.me/submissions/219c68dc-c8d6-460c-8fd5-fd19d164bbbd

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (a : Real) (x y z : E4) :
    A tau (a • x) y z = a * A tau x y z := by
  simp only [A, A0, C, mForm, PiLp.smul_apply, smul_eq_mul]
  ring
end SoberonConvexBody.Tensors
