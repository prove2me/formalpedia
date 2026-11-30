-- Prove2me | solution 1 for Komlos.exists_isColouring_forall_abs_sum_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:05:40.097607+00:00
-- url     : https://prove2.me/submissions/e2aae8b8-2efc-4a67-8e48-4a03730cf640

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Theorems.hex_91.hex_37.Thm_Komlos_discrepancy_le_of_forall_norm_le_one
public import Theorems.hex_ba.hex_d3.Thm_Komlos_colouringDiscrepancy_le_iff
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_ab.hex_5f.Thm_Komlos_cubeP_neg
public import Theorems.hex_15.hex_38.Thm_Komlos_discrepancy_le_iff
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
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ ε : ι → ℝ, IsColouring ε ∧ ∀ k, |(∑ i, ε i • v i) k| ≤ 36 := by
  obtain ⟨ε, hε, hbd⟩ := discrepancy_le_iff.1 (discrepancy_le_of_forall_norm_le_one v hv)
  rw [colouringDiscrepancy_le_iff (by norm_num)] at hbd
  refine ⟨ε, hε, ?_⟩
  intro k
  simpa [mul_comm] using hbd k
end Komlos
