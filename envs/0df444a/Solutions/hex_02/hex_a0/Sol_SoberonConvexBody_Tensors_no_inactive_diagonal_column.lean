-- Prove2me | solution 1 for SoberonConvexBody.Tensors.no_inactive_diagonal_column
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:15.515143+00:00
-- url     : https://prove2.me/submissions/d31445dd-fad0-47d1-83ab-11ced566de8d

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_26.hex_7d.Thm_SoberonConvexBody_Tensors_inner_mOperator
import Theorems.hex_ed.hex_23.Thm_SoberonConvexBody_Tensors_IsONFrame_ext_inner
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_b9.hex_a6.Thm_SoberonConvexBody_Tensors_mOperator_eigen_first_zero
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
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (q : Fin 4 -> E4) (hq : IsONFrame q)
    (j : Fin 4) (hc : q j 0 = 0)
    (hm : forall i, i ≠ j -> mForm (q i) (q j) = 0) : False := by
  have he : mOperator (q j) = mForm (q j) (q j) • q j := by
    apply hq.ext_inner
    intro i
    rw [inner_mOperator, real_inner_smul_right, hq i j]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij, hm i hij]
  have hz := mOperator_eigen_first_zero (q j) (mForm (q j) (q j)) hc he
  have hn := hq.norm_eq_one j
  rw [hz, norm_zero] at hn
  norm_num at hn
end SoberonConvexBody.Tensors
