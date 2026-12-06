-- Prove2me | solution 1 for GlobalTheory.WtInterlaceC.good_top_grid
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:36.432303+00:00
-- url     : https://prove2.me/submissions/0d6bb370-5985-40d1-ad13-5613405bd21a

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_a9.hex_32.Thm_GlobalTheory_FunObj_a_le
import Theorems.hex_90.hex_d9.Thm_GlobalTheory_FunObj_low_lt_a
import Theorems.hex_cb.hex_a0.Thm_GlobalTheory_FunObj_num_b_le
import Theorems.hex_69.hex_b6.Thm_GlobalTheory_FunObj_num_cloud
import Theorems.hex_b9.hex_90.Thm_GlobalTheory_FunObj_num_eb
import Theorems.hex_94.hex_21.Thm_GlobalTheory_FunObj_v_lt_a
import Theorems.hex_7d.hex_c5.Thm_GlobalTheory_SignedHC_GridData_a_sub_a
import Theorems.hex_23.hex_85.Thm_GlobalTheory_SignedHC_GridData_entries_parD
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
import Theorems.hex_67.hex_83.Thm_GlobalTheory_SignedHC_GridData_mem_cloudHalf
import Theorems.hex_d4.hex_ba.Thm_GlobalTheory_SignedHC_GridData_mem_lows
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_SignedHC_GridData_mem_weightX
import Theorems.hex_24.hex_51.Thm_GlobalTheory_WtInterlaceC_Good_union
import Theorems.hex_e0.hex_37.Thm_GlobalTheory_WtInterlaceC_chiGrid_row_entries_lower_bound
import Theorems.hex_fd.hex_95.Thm_GlobalTheory_WtInterlaceC_chiGrid_row_entries_upper_bound
import Theorems.hex_e9.hex_c8.Thm_GlobalTheory_WtInterlaceC_good_U
import Theorems.hex_3b.hex_e2.Thm_GlobalTheory_WtInterlaceC_good_congr
import Theorems.hex_91.hex_c5.Thm_GlobalTheory_WtInterlaceC_good_family
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_WtInterlaceC_good_pair
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_WtInterlaceC_good_single
import Theorems.hex_88.hex_b9.Thm_GlobalTheory_WtInterlaceC_lb_U
import Theorems.hex_6b.hex_4c.Thm_GlobalTheory_WtInterlaceC_one_pow_not_mem_height_one_asIdeal
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_WtInterlaceC_ub_U
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
section Comb
variable {G : GlobalTheory.SignedHC.GridData}
end Comb
end GlobalTheory.ChiGrid
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
theorem solution : Good 0 1 1 ((Γ).weightX D.R.m) (entries ((Γ).parD D.R.m D.R.m)) := by
  have hm : (Γ).m = D.R.m := rfl
  have hk : (Γ).k = D.R.k := rfl
  have hk2 : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have FU := good_family (fun i => (Γ).blockC' i ∪ {(Γ).a i}) (fun i => (Γ).blockC i) 1 D.R.m
    (fun i h1 h2 => good_U D C τ h1 (by omega)) fun i j h1 h2 h3 x hx y hy =>
      lt_of_lt_of_le (ub_U D C τ (by omega) (by omega) hy)
        ((a_add_le (G := Γ) h2).trans (lb_U D C τ h1 (by omega) hx))
  have FV := good_family (fun j => {(Γ).vHalf j}) (fun j => {((Γ).v j : ℚ)}) 2 (D.R.k - 1)
    (fun j _ _ => good_pair (by unfold GridData.vHalf; linarith)) fun i j h1 h2 h3 x hx y hy => by
      have hv : (Γ).v j < (Γ).v i := (Γ).v_anti i j h1 h2 (by rw [hk]; omega)
      have hv' : ((Γ).v j : ℚ) + 1 ≤ (Γ).v i := by exact_mod_cast hv
      simp only [mem_union, mem_singleton, GridData.vHalf] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
  have FW := good_family (fun l => (Γ).blockMPlus l) (fun l => {-((Γ).b l : ℚ)} ∪ (Γ).blockM l) 1 D.R.m
    (fun l h1 h2 => one_pow_not_mem_height_one_asIdeal D C τ h1 (by omega)) fun i j h1 h2 h3 x hx y hy => by
      have e1 := num_eb D C τ (l := i) h1 (by omega)
      have e2 := num_b_le D C τ (i := i + 1) (j := j) (by omega) h2 (by omega)
      have e3 := chiGrid_row_entries_lower_bound D C τ h1 (by omega) hx
      have e4 := chiGrid_row_entries_upper_bound D C τ (by omega) (by omega) hy
      have ht : (0 : ℚ) ≤ D.R.t := by positivity
      linarith
  have memU : ∀ y ∈ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC' i ∪ {(Γ).a i}) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC i), ∃ i, 1 ≤ i ∧ i ≤ D.R.m ∧
        y ∈ ((Γ).blockC' i ∪ {(Γ).a i}) ∪ (Γ).blockC i := by
    intro y hy
    rw [← biUnion_union] at hy
    obtain ⟨i, hi, hy⟩ := mem_biUnion.1 hy
    rw [mem_Ico] at hi
    exact ⟨i, hi.1, by omega, hy⟩
  have memV : ∀ y ∈ (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({(Γ).vHalf j} : Finset ℚ)) ∪
      (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({((Γ).v j : ℚ)} : Finset ℚ)), ∃ j, 2 ≤ j ∧ j ≤ D.R.k ∧
        (y = (Γ).vHalf j ∨ y = (Γ).v j) := by
    intro y hy
    rw [← biUnion_union] at hy
    obtain ⟨j, hj, hy⟩ := mem_biUnion.1 hy
    rw [mem_Ico] at hj
    simp only [mem_union, mem_singleton] at hy
    exact ⟨j, hj.1, by omega, hy⟩
  have memW : ∀ y ∈ (Ico 1 (1 + D.R.m)).biUnion (fun l => (Γ).blockMPlus l) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun l => {-((Γ).b l : ℚ)} ∪ (Γ).blockM l), ∃ l, 1 ≤ l ∧ l ≤ D.R.m ∧
        y ∈ (Γ).blockMPlus l ∪ ({-((Γ).b l : ℚ)} ∪ (Γ).blockM l) := by
    intro y hy
    rw [← biUnion_union] at hy
    obtain ⟨l, hl, hy⟩ := mem_biUnion.1 hy
    rw [mem_Ico] at hl
    exact ⟨l, hl.1, by omega, hy⟩
  have T1 := (good_single ((Γ).a 0)).union FU (fun x hx y hy => by
      obtain ⟨i, h1, h2, hy⟩ := memU y hy
      have hx' : x = (Γ).a 0 := by simpa using hx
      rw [hx']
      exact lt_of_lt_of_le (ub_U D C τ h1 h2 hy) (a_add_le (G := Γ) (by omega)))
    (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  have lb1 : ∀ x ∈ ({(Γ).a 0} ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC' i ∪ {(Γ).a i})) ∪
      (∅ ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC i)), (Γ).a (Γ).m ≤ x := by
    intro x hx
    simp only [empty_union] at hx
    rcases mem_union.1 hx with hx | hx
    · rcases mem_union.1 hx with hx | hx
      · rw [mem_singleton.1 hx]; exact a_le D C τ (Nat.zero_le _)
      · obtain ⟨i, h1, h2, hx⟩ := memU x (mem_union_left _ hx)
        exact (a_le D C τ (by rw [hm]; exact h2)).trans (lb_U D C τ h1 h2 hx)
    · obtain ⟨i, h1, h2, hx⟩ := memU x (mem_union_right _ hx)
      exact (a_le D C τ (by rw [hm]; exact h2)).trans (lb_U D C τ h1 h2 hx)
  have T2 := T1.union FV (fun x hx y hy => by
      obtain ⟨j, h1, h2, hy⟩ := memV y hy
      have := v_lt_a D C τ h1 h2
      have := lb1 x hx
      rcases hy with rfl | rfl
      · unfold GridData.vHalf; linarith
      · linarith)
    (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  have hb1 : -((Γ).b 1 : ℚ) < (Γ).a (Γ).m := low_lt_a D C τ le_rfl
  have T3 := T2.union FW (fun x hx y hy => by
      obtain ⟨l, h1, h2, hy⟩ := memW y hy
      have e1 := chiGrid_row_entries_upper_bound D C τ h1 h2 hy
      have e2 := num_b_le D C τ (i := 1) (j := l) le_rfl h1 h2
      have lx : -((Γ).b 1 : ℚ) < x := by
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · linarith [lb1 x (mem_union_left _ hx)]
          · obtain ⟨j, h1, h2, hx⟩ := memV x (mem_union_left _ hx)
            have := num_cloud D C τ h1 h2
            rcases hx with rfl | rfl
            · unfold GridData.vHalf; linarith
            · linarith
        · rcases mem_union.1 hx with hx | hx
          · linarith [lb1 x (mem_union_right _ hx)]
          · obtain ⟨j, h1, h2, hx⟩ := memV x (mem_union_right _ hx)
            have := num_cloud D C τ h1 h2
            rcases hx with rfl | rfl
            · unfold GridData.vHalf; linarith
            · linarith
      linarith)
    (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  have hA : {(Γ).a 0} ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC' i ∪ {(Γ).a i}) ∪
      (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({(Γ).vHalf j} : Finset ℚ)) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun l => (Γ).blockMPlus l) = (Γ).weightX D.R.m := by
    ext x
    simp only [mem_union, mem_singleton, mem_biUnion, mem_Ico, GridData.mem_weightX, GridData.mem_tops,
      GridData.mem_cloudHalf, hm, hk]
    constructor
    · rintro (((hx | ⟨i, ⟨h1, h2⟩, hx | hx⟩) | ⟨j, ⟨h1, h2⟩, hx⟩) | ⟨l, ⟨h1, h2⟩, hx⟩)
      · exact Or.inl ⟨0, Nat.zero_le _, hx⟩
      · exact Or.inr (Or.inr (Or.inl ⟨i, h1, by omega, hx⟩))
      · exact Or.inl ⟨i, by omega, hx⟩
      · exact Or.inr (Or.inl ⟨j, h1, by omega, hx⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨l, h1, by omega, hx⟩))
    · rintro (⟨i, hi, hx⟩ | ⟨j, h1, h2, hx⟩ | ⟨i, h1, h2, hx⟩ | ⟨l, h1, h2, hx⟩)
      · rcases Nat.eq_zero_or_pos i with rfl | h
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inl (Or.inr ⟨i, ⟨h, by omega⟩, Or.inr hx⟩))
      · exact Or.inl (Or.inr ⟨j, ⟨h1, by omega⟩, hx⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨i, ⟨h1, by omega⟩, Or.inl hx⟩))
      · exact Or.inr ⟨l, ⟨h1, by omega⟩, hx⟩
  have hB : ∅ ∪ (Ico 1 (1 + D.R.m)).biUnion (fun i => (Γ).blockC i) ∪
      (Ico 2 (2 + (D.R.k - 1))).biUnion (fun j => ({((Γ).v j : ℚ)} : Finset ℚ)) ∪
      (Ico 1 (1 + D.R.m)).biUnion (fun l => {-((Γ).b l : ℚ)} ∪ (Γ).blockM l) = entries ((Γ).parD D.R.m D.R.m) := by
    ext x
    rw [GridData.entries_parD]
    simp only [empty_union, mem_union, mem_singleton, mem_biUnion, mem_Ico, mem_Icc, GridData.mem_cloud,
      GridData.mem_lows, hm, hk]
    constructor
    · rintro ((⟨i, ⟨h1, h2⟩, hx⟩ | ⟨j, ⟨h1, h2⟩, hx⟩) | ⟨l, ⟨h1, h2⟩, hx | hx⟩)
      · exact Or.inr ⟨i, ⟨by omega, by omega⟩, hx⟩
      · exact Or.inl (Or.inl (Or.inl ⟨j, h1, by omega, hx⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨l, h1, by omega, hx⟩))
      · exact Or.inl (Or.inr ⟨l, ⟨h1, by omega⟩, hx⟩)
    · rintro (((⟨j, h1, h2, hx⟩ | ⟨l, h1, h2, hx⟩) | ⟨l, ⟨h1, h2⟩, hx⟩) | ⟨i, ⟨h1, h2⟩, hx⟩)
      · exact Or.inl (Or.inr ⟨j, ⟨h1, by omega⟩, hx⟩)
      · exact Or.inr ⟨l, ⟨h1, by omega⟩, Or.inl hx⟩
      · exact Or.inr ⟨l, ⟨h1, by omega⟩, Or.inr hx⟩
      · exact Or.inl (Or.inl ⟨i, ⟨by omega, by omega⟩, hx⟩)
  exact good_congr T3 hA hB
