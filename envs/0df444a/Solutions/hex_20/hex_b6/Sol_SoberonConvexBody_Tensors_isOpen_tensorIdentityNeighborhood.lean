-- Prove2me | solution 1 for SoberonConvexBody.Tensors.isOpen_tensorIdentityNeighborhood
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:24.054191+00:00
-- url     : https://prove2.me/submissions/77a2caea-b93e-40fa-b3bd-e06e062da97a

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution : IsOpen tensorIdentityNeighborhood := by
  unfold tensorIdentityNeighborhood localW localV1 localV2 localV3 localE localD localB mForm C
  simp only [Set.setOf_and]
  repeat' apply IsOpen.inter
  all_goals
    apply isOpen_lt
    all_goals fun_prop
end SoberonConvexBody.Tensors
