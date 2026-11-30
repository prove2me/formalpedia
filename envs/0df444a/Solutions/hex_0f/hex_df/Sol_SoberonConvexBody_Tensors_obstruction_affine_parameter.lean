-- Prove2me | solution 1 for SoberonConvexBody.Tensors.obstruction_affine_parameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:46.917152+00:00
-- url     : https://prove2.me/submissions/33d546ad-5914-47dc-afaa-a36934bd5175

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4) :
    obstruction tau q = obstruction 0 q + tau • tensorPerturbation q := by
  ext i
  fin_cases i <;>
    simp [obstruction, tensorPerturbation, A, PiLp.toLp_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
end SoberonConvexBody.Tensors
