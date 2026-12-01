-- Prove2me | solution 1 for ThreeFlow.Inst.pairData_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:35:43.169433+00:00
-- url     : https://prove2.me/submissions/7cb10d13-7f7d-4a51-81af-fa13f04e1511

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_2e.hex_29.Thm_ThreeFlow_Inst_Ends_mem_S
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution (hI : I.Good) (hdig : I.NoDigon) {u : V} (hu : u ∈ I.W) {p q : E}
    (hp : p ∈ I.M.cut {u}) (hq : q ∈ I.M.cut {u}) (hpq : p ≠ q) (hbz : other I.M u q ≠ I.z) :
    PairData I.M u p q (other I.M u p) (other I.M u q) ∧ other I.M u q ∈ I.W := by
  obtain ⟨hpe, hpu⟩ := ends_other hp
  obtain ⟨hqe, hqu⟩ := ends_other hq
  have hbW : other I.M u q ∈ I.W := mem_W.mpr ⟨hbz, (Ends.mem_S hI hqe).2⟩
  refine ⟨⟨hpq, hpe, hqe, Ne.symm hpu, Ne.symm hqu, fun hab => ?_⟩, hbW⟩
  rw [hab] at hpe
  exact hdig p q hpq u hu _ hbW (Ne.symm hqu) hpe hqe
end ThreeFlow.Inst
