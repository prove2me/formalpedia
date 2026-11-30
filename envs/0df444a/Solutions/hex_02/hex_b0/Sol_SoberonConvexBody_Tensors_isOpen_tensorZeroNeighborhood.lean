-- Prove2me | solution 1 for SoberonConvexBody.Tensors.isOpen_tensorZeroNeighborhood
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:50.41638+00:00
-- url     : https://prove2.me/submissions/ba3edf6f-9066-45bb-a68d-184f7675fbb6

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Theorems.hex_5c.hex_7e.Thm_SoberonConvexBody_Tensors_continuous_reframe
import Theorems.hex_20.hex_b6.Thm_SoberonConvexBody_Tensors_isOpen_tensorIdentityNeighborhood


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution : IsOpen tensorZeroNeighborhood := by
  unfold tensorZeroNeighborhood
  apply isOpen_iUnion
  intro p
  apply isOpen_iUnion
  intro s
  exact isOpen_tensorIdentityNeighborhood.preimage (continuous_reframe p s)
end SoberonConvexBody.Tensors
