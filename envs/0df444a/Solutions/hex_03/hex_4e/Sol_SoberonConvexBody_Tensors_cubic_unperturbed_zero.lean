-- Prove2me | solution 1 for SoberonConvexBody.Tensors.cubic_unperturbed_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:54.38182+00:00
-- url     : https://prove2.me/submissions/10798d7f-1006-4941-af21-73f48f9bfb67

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_6a.hex_81.Thm_SoberonConvexBody_Tensors_cubic_zero_of_obstruction_zero
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_4a.hex_a3.Thm_SoberonConvexBody_Tensors_three_mul_A0
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (q : Fin 4 -> E4)
    (hz : obstruction 0 q = 0) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    q i 0 * mForm (q j) (q k) + q j 0 * mForm (q i) (q k) +
      q k 0 * mForm (q i) (q j) = 0 := by
  have h := cubic_zero_of_obstruction_zero 0 q hz i j k hij hik hjk
  rw [A_zero] at h
  rw [← three_mul_A0, h, mul_zero]
end SoberonConvexBody.Tensors
