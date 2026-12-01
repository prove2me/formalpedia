-- Prove2me | solution 1 for ThreeFlow.Inst.contrRoot_measure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:53.918826+00:00
-- url     : https://prove2.me/submissions/1e5a53c9-3122-4b1c-839c-3e51f83939d4

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_ee.hex_fa.Thm_ThreeFlow_Inst_subset_S_of
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
public import Theorems.hex_8a.hex_a6.Thm_ThreeFlow_contrM_act_subset
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.contrRoot_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution (hI : I.Pre) (hAW : A ⊆ I.W) (hne : A ≠ I.W) :
    (I.contrRoot A g).measure < I.measure := by
  obtain ⟨w, hwW, hwA⟩ : ∃ w ∈ I.W, w ∉ A := by
    by_contra h
    push Not at h
    exact hne (Subset.antisymm hAW h)
  have hz := z_not_mem_of hAW
  have hsub : insert w (insert I.z A) ⊆ I.S := by
    intro v hv
    simp only [mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact (mem_W.mp hwW).2
    · exact hI.z_mem
    · exact subset_S_of hAW hv
  have hwz : w ≠ I.z := (mem_W.mp hwW).1
  have hcard : (insert w (insert I.z A)).card = A.card + 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem hz]
    simp [hwz, hwA]
  have h1 := card_le_card hsub
  have h2 : (I.contrRoot A g).S.card ≤ A.card + 1 := by
    simp only [contrRoot]
    exact (card_insert_le _ _)
  have h3 : (I.contrRoot A g).M.act.card ≤ I.M.act.card := card_le_card (contrM_act_subset I.M)
  simp only [measure]
  omega
end ThreeFlow.Inst
