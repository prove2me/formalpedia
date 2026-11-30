-- Prove2me | solution 1 for Komlos.discrepancy_le_of_forall_sum_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:58:26.100589+00:00
-- url     : https://prove2.me/submissions/dabbd499-6f8b-4a29-bf03-6ee1a479baf5

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Theorems.hex_3f.hex_4a.Thm_Komlos_discrepancy_le_of_forall_sum_sq_le_one
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_ab.hex_5f.Thm_Komlos_cubeP_neg
public import Theorems.hex_d8.hex_11.Thm_Komlos_discrepancy_smul
public import Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
public import Theorems.hex_fd.hex_9c.Thm_Komlos_gridF_neg
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.cubeP_apply
attribute [local simp] Komlos.cubeP_neg
attribute [local simp] Komlos.gridEmb_apply
attribute [local simp] Komlos.gridF_neg
attribute [local simp] Komlos.push_apply
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
namespace Komlos
theorem _root_.solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ C ^ 2) :
    discrepancy A ≤ 36 * C := by
  refine le_of_forall_pos_le_add ?_
  intro δ hδ
  rw [show 36 * C + δ = (C + δ / 36) * 36 by ring,
    ← inv_mul_le_iff₀ (by positivity : 0 < C + δ / 36),
    ← abs_of_pos (by positivity : 0 < (C + δ / 36)⁻¹), ← discrepancy_smul]
  apply discrepancy_le_of_forall_sum_sq_le_one
  intro j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [inv_pow, inv_mul_le_one₀ (by positivity)]
  refine (hA j).trans (pow_le_pow_left₀ hC ?_ 2)
  exact le_add_of_nonneg_right (by positivity)
end Komlos
