-- Prove2me | solution 1 for SoberonConvexBody.Tensors.A_add_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:57.524879+00:00
-- url     : https://prove2.me/submissions/bfc2fb88-e1f6-4c31-8bdd-6d33125d728a

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (x y z v : E4) :
    A tau x (y + v) z = A tau x y z + A tau x v z := by
  simp only [A, A0, C, mForm, PiLp.add_apply]
  ring
end SoberonConvexBody.Tensors
