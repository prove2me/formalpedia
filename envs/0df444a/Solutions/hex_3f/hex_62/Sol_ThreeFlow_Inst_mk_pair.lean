-- Prove2me | solution 1 for ThreeFlow.Inst.mk_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:36:56.802527+00:00
-- url     : https://prove2.me/submissions/8ef5f51c-59f3-4539-91da-decf9972318c

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_14.hex_5e.Thm_ThreeFlow_Inst_pairData_of
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm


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
theorem _root_.solution (hI : I.Good) (hdig : I.NoDigon) {u : V} (hu : u ∈ I.W) {x y : E}
    (hx : x ∈ I.M.cut {u}) (hy : y ∈ I.M.cut {u}) (hxy : x ≠ y)
    (hR : ¬ (other I.M u x = I.z ∧ other I.M u y = I.z)) :
    ∃ p q a b, ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) ∧ PairData I.M u p q a b ∧ b ∈ I.W := by
  by_cases hyz : other I.M u y = I.z
  · have hxz : other I.M u x ≠ I.z := fun h => hR ⟨h, hyz⟩
    obtain ⟨h1, h2⟩ := pairData_of hI hdig hu hy hx (Ne.symm hxy) hxz
    exact ⟨y, x, _, _, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  · obtain ⟨h1, h2⟩ := pairData_of hI hdig hu hx hy hxy hyz
    exact ⟨x, y, _, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
end ThreeFlow.Inst
