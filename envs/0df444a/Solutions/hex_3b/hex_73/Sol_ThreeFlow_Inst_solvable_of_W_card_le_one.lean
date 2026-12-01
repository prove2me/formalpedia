-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_W_card_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:10:02.135177+00:00
-- url     : https://prove2.me/submissions/cdc87337-0316-4cb2-b922-ca5b04b8adf2

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_35.hex_74.Thm_ThreeFlow_bd_congr_at
public import Theorems.hex_31.hex_80.Thm_ThreeFlow_bd_eq_zero_of_not_mem
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_38.hex_7e.Thm_SixFlow_MG_sum_bd


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution (I : Inst V E) (hI : I.Good) (hW : I.W.card ≤ 1) :
    I.Solvable := by
  let f : E → ZMod 3 := fun e => if e ∈ I.M.cut {I.z} then I.D e else 1
  refine ⟨f, fun e he => ?_, fun e he => by simp [f, he], ?_⟩
  · by_cases h : e ∈ I.M.cut {I.z}
    · simpa [f, h] using hI.D_ne e h
    · simp [f, h]
  have hz : I.M.bd f I.z = I.β I.z := by
    rw [← hI.D_bd]
    exact bd_congr_at _ fun e he => by simp [f, he]
  have hout : ∀ v, v ∉ I.S → I.M.bd f v = I.β v := fun v hv => by
    rw [bd_eq_zero_of_not_mem hI.ends f hv, hI.β_out v hv]
  funext v
  by_cases hvz : v = I.z
  · rw [hvz, hz]
  by_cases hvS : v ∉ I.S
  · exact hout v hvS
  push Not at hvS
  have hvW : v ∈ I.W := mem_W.mpr ⟨hvz, hvS⟩
  have hWv : I.W = {v} := by
    ext w
    rw [mem_singleton]
    exact ⟨fun hw => card_le_one.mp hW w hw v hvW, fun hw => hw ▸ hvW⟩
  have hsum := MG.sum_bd (M := I.M) f
  have hrest : ∀ w, w ≠ v → I.M.bd f w = I.β w := by
    intro w hw
    by_cases hwz : w = I.z
    · rw [hwz, hz]
    · have : w ∉ I.S := by
        intro hwS
        have : w ∈ I.W := mem_W.mpr ⟨hwz, hwS⟩
        rw [hWv, mem_singleton] at this
        exact hw this
      exact hout w this
  rw [← add_sum_erase _ _ (mem_univ v)] at hsum
  have h2 := hI.sum_β
  rw [← add_sum_erase _ _ (mem_univ v)] at h2
  rw [sum_congr rfl fun w hw => hrest w (ne_of_mem_erase hw)] at hsum
  have : I.M.bd f v = -∑ x ∈ univ.erase v, I.β x := eq_neg_of_add_eq_zero_left hsum
  rw [this]
  exact (eq_neg_of_add_eq_zero_left h2).symm
end ThreeFlow.Inst
