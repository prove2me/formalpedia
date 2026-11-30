-- Prove2me | solution 1 for Komlos.discrepancy_le_of_forall_sum_sq_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:51:18.737987+00:00
-- url     : https://prove2.me/submissions/bf6ca64e-1af1-49f6-a057-871443920687

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Theorems.hex_21.hex_77.Thm_Komlos_discrepancy_le_of_forall_sum_sq_le_one_fin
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
theorem _root_.solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : discrepancy A ≤ 36 := by
  classical
  set e := Fintype.equivFin m
  set f := Fintype.equivFin n
  have hA' (j) : ∑ i, (A.reindex e f) i j ^ 2 ≤ 1 :=
    (e.symm.sum_comp fun i ↦ A i (f.symm j) ^ 2).trans_le (hA _)
  obtain ⟨ε, hε, hbd⟩ := discrepancy_le_iff.1
    (discrepancy_le_of_forall_sum_sq_le_one_fin (A.reindex e f) hA')
  refine discrepancy_le_iff.2 ⟨ε ∘ f, ?_, ?_⟩
  · intro j
    exact hε (f j)
  · rw [colouringDiscrepancy_le_iff (by norm_num)] at hbd ⊢
    intro i
    rw [← f.symm.sum_comp]
    simpa using hbd (e i)
end Komlos
