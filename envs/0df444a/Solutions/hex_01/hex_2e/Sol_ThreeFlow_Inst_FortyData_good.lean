-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:35:31.63495+00:00
-- url     : https://prove2.me/submissions/208c73c1-104e-4fa5-b342-78d0a93132a2

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_08.hex_94.Thm_ThreeFlow_PairData_mem_cut_lift_iff
public import Theorems.hex_5f.hex_eb.Thm_ThreeFlow_PairData_bd_lift_eq
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_b8.hex_e6.Thm_ThreeFlow_Inst_FortyData_u_ne_z
public import Theorems.hex_a8.hex_24.Thm_ThreeFlow_Inst_FortyData_b1_ne_z
public import Theorems.hex_e2.hex_b3.Thm_ThreeFlow_Inst_FortyData_b2_ne_z
public import Theorems.hex_1a.hex_bf.Thm_ThreeFlow_Inst_FortyData_W_eq
public import Theorems.hex_72.hex_ab.Thm_ThreeFlow_Inst_FortyData_d_z
public import Theorems.hex_57.hex_e4.Thm_ThreeFlow_Inst_FortyData_cut_card
public import Theorems.hex_f8.hex_ed.Thm_ThreeFlow_Inst_FortyData_ebtw_eq
public import Theorems.hex_39.hex_d1.Thm_ThreeFlow_Inst_FortyData_ends_J
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_66.hex_65.Thm_ThreeFlow_Inst_W_eq
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_6f.hex_ae.Thm_ThreeFlow_PairData_cut_card
public import Theorems.hex_95.hex_e5.Thm_ThreeFlow_cutOK_of_roomy_sub_two
public import Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.forty_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF
namespace ThreeFlow.Inst.FortyData
theorem _root_.solution (hI : I.Good) (hR : I.NoTight) (hloop : ∀ e ∈ I.M.act, I.M.src e ≠ I.M.tgt e)
    (h4 : I.d {u} = 4) (hβ : I.β u = 0) : (I.forty u p1 q1 b1 p2 q2 b2).Good := by
  have huz := hF.u_ne_z
  have hzu : I.z ∉ ({u} : Finset V) := by simpa using Ne.symm huz
  refine ⟨mem_erase.mpr ⟨Ne.symm huz, hI.z_mem⟩, fun e he => hF.ends_J hI hloop he,
    fun v hv => ?_, hI.sum_β, fun e he => ?_, ?_, ?_, ?_⟩
  · by_cases hvu : v = u
    · subst hvu
      exact hβ
    · exact hI.β_out v fun h => hv (mem_erase.mpr ⟨hvu, h⟩)
  · have hu1 : u ∉ ({I.z} : Finset V) := by simpa using huz
    have hb1 : b1 ∉ ({I.z} : Finset V) := by simpa using hF.b1_ne_z
    have hb2 : b2 ∉ ({I.z} : Finset V) := by simpa using hF.b2_ne_z
    change e ∈ (liftPair (liftPair I.M u p1 q1 b1) u p2 q2 b2).cut {I.z} at he
    rw [hF.h2.mem_cut_lift_iff hu1 hb2, hF.h1.mem_cut_lift_iff hu1 hb1] at he
    exact hI.D_ne e he.1.1
  · change (liftPair (liftPair I.M u p1 q1 b1) u p2 q2 b2).bd I.D I.z = I.β I.z
    rw [hF.h2.bd_lift_eq _ (Ne.symm huz) (Ne.symm hF.b2_ne_z),
      hF.h1.bd_lift_eq _ (Ne.symm huz) (Ne.symm hF.b1_ne_z), hI.D_bd]
  · change RootOK ((I.forty u p1 q1 b1 p2 q2 b2).d {I.z}) (I.β I.z)
    rw [hF.d_z]
    exact hI.root
  · intro B hB hne hBW
    rw [hF.W_eq] at hB hBW
    have huB : u ∉ B := fun h => (ne_of_mem_erase (hB h)) rfl
    have hBW' : B ⊆ I.W := hB.trans (erase_subset _ _)
    have hBne : B ≠ I.W := fun h => huB (h ▸ hF.hu)
    have hcc := hF.cut_card huB
    have hbs : (I.forty u p1 q1 b1 p2 q2 b2).bs B = I.bs B := rfl
    rw [hbs]
    by_cases k1 : a1 ∈ B ∧ b1 ∈ B <;> by_cases k2 : a2 ∈ B ∧ b2 ∈ B
    · rw [if_pos k1, if_pos k2] at hcc
      have he4 := hF.ebtw_eq h4 huB k1.1 k1.2 k2.1 k2.2
      have hins := cut_card_insert I.M B huB
      have hcut := hI.cuts (insert u B) (insert_subset hF.hu hBW') (insert_nonempty _ _) (by
        intro h
        apply hBW
        rw [← h, erase_insert huB])
      have hbs' : I.bs (insert u B) = I.bs B := by
        simp only [bs]
        rw [sum_insert huB, hβ, zero_add]
      rw [hbs'] at hcut
      simp only [d] at hcut hcc h4 ⊢
      rw [he4, h4] at hins
      have : (I.forty u p1 q1 b1 p2 q2 b2).d B = (I.M.cut (insert u B)).card := by
        simp only [d]
        omega
      simp only [d] at this
      rw [this]
      exact hcut
    · rw [if_pos k1, if_neg k2] at hcc
      have h2c : 2 ≤ B.card := one_lt_card.mpr ⟨a1, k1.1, b1, k1.2, hF.h1.hab⟩
      have := cutOK_of_roomy_sub_two (hR B hBW' h2c hBne)
      rwa [show (I.forty u p1 q1 b1 p2 q2 b2).d B = I.d B - 2 by omega]
    · rw [if_neg k1, if_pos k2] at hcc
      have h2c : 2 ≤ B.card := one_lt_card.mpr ⟨a2, k2.1, b2, k2.2, hF.h2.hab⟩
      have := cutOK_of_roomy_sub_two (hR B hBW' h2c hBne)
      rwa [show (I.forty u p1 q1 b1 p2 q2 b2).d B = I.d B - 2 by omega]
    · rw [if_neg k1, if_neg k2] at hcc
      rw [show (I.forty u p1 q1 b1 p2 q2 b2).d B = I.d B by omega]
      exact hI.cuts B hBW' hne hBne
end ThreeFlow.Inst.FortyData
