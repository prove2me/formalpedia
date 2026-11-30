-- Prove2me | solution 1 for SoberonConvexBody.Tensors.obstruction_zero_ne_of_all_first_coordinates_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:59.253441+00:00
-- url     : https://prove2.me/submissions/c5a583bc-5b46-4870-b15f-2a95c981c7f2

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Theorems.hex_27.hex_08.Thm_SoberonConvexBody_Tensors_quartet_ne_zero_of_four_active
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_41.hex_0f.Thm_SoberonConvexBody_Tensors_obstruction_eq_zero_iff
import Theorems.hex_4a.hex_a3.Thm_SoberonConvexBody_Tensors_three_mul_A0
import Theorems.hex_2b.hex_19.Thm_SoberonConvexBody_Tensors_three_mul_B
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (q : Fin 4 -> E4) (hactive : forall i, q i 0 ≠ 0) :
    obstruction 0 q ≠ 0 := by
  intro hz
  obtain ⟨h123, h023, h013, h012, hB⟩ :=
    (obstruction_eq_zero_iff 0 q).mp hz
  simp only [A_zero] at h123 h023 h013 h012
  have e012 : q 0 0 * mForm (q 1) (q 2) +
      q 1 0 * mForm (q 0) (q 2) + q 2 0 * mForm (q 0) (q 1) = 0 := by
    rw [<- three_mul_A0, h012] <;> ring
  have e013 : q 0 0 * mForm (q 1) (q 3) +
      q 1 0 * mForm (q 0) (q 3) + q 3 0 * mForm (q 0) (q 1) = 0 := by
    rw [<- three_mul_A0, h013] <;> ring
  have e023 : q 0 0 * mForm (q 2) (q 3) +
      q 2 0 * mForm (q 0) (q 3) + q 3 0 * mForm (q 0) (q 2) = 0 := by
    rw [<- three_mul_A0, h023] <;> ring
  have e123 : q 1 0 * mForm (q 2) (q 3) +
      q 2 0 * mForm (q 1) (q 3) + q 3 0 * mForm (q 1) (q 2) = 0 := by
    rw [<- three_mul_A0, h123] <;> ring
  have hnz := quartet_ne_zero_of_four_active
    (q 0 0) (q 1 0) (q 2 0) (q 3 0)
    (mForm (q 0) (q 1)) (mForm (q 0) (q 2)) (mForm (q 0) (q 3))
    (mForm (q 1) (q 2)) (mForm (q 1) (q 3)) (mForm (q 2) (q 3))
    (hactive 0) (hactive 1) (hactive 2) (hactive 3) e012 e013 e023 e123
  apply hnz
  change nForm (q 0) (q 1) * nForm (q 2) (q 3) +
    nForm (q 0) (q 2) * nForm (q 1) (q 3) +
    nForm (q 0) (q 3) * nForm (q 1) (q 2) = 0
  rw [<- three_mul_B, hB]
  ring
end SoberonConvexBody.Tensors
