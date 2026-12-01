-- Prove2me | solution 1 for ThreeFlow.Inst.contrW_bs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:57.264907+00:00
-- url     : https://prove2.me/submissions/5dfd1aa7-4e96-4140-b11c-b8132b566fbb

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_71.hex_b0.Thm_P2M_ThreeFlow_Inst_contrW___eq_efb2b391be78
public import Theorems.hex_c9.hex_22.Thm_ThreeFlow_Inst_contrW_B_inter
attribute [local simp] ThreeFlow.Inst.contrW_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}
namespace ThreeFlow.Inst
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W) :
    (I.contrW A a).bs B = I.bs (expand A a B) := by
  have hBA := contrW_B_inter ha hAW hB
  simp only [bs, contrW_β_eq ha, sum_add_distrib, expand]
  rw [sum_ite_eq']
  split_ifs with haB
  · have hdisj : Disjoint B A ↔ False := by
      simp only [iff_false, not_disjoint_iff]
      exact ⟨a, haB, ha⟩
    have h1 : B ∩ A = {a} := by
      ext v
      simp only [mem_inter, mem_singleton]
      exact ⟨fun h => hBA v h.1 h.2, fun h => h ▸ ⟨haB, ha⟩⟩
    have h3 := sum_union_inter (s₁ := B) (s₂ := A) (f := I.β)
    rw [h1, sum_singleton] at h3
    have h2 : ∑ x ∈ B, (if x ∈ A then 0 else I.β x) = ∑ x ∈ B, I.β x - I.β a := by
      rw [← add_sum_erase B _ haB, ← add_sum_erase B _ haB]
      simp only [ha, if_true, zero_add]
      rw [add_sub_cancel_left]
      refine sum_congr rfl fun v hv => ?_
      have : v ∉ A := fun h => (ne_of_mem_erase hv) (hBA v (mem_of_mem_erase hv) h)
      simp [this]
    rw [h2]
    linear_combination (-1 : ZMod 3) * h3
  · simp only [zero_add]
    refine sum_congr rfl fun v hv => ?_
    have : v ∉ A := fun h => haB (hBA v hv h ▸ hv)
    simp [this]
end ThreeFlow.Inst
