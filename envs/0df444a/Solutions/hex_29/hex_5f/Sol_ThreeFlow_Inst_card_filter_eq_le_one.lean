-- Prove2me | solution 1 for ThreeFlow.Inst.card_filter_eq_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:39:07.890528+00:00
-- url     : https://prove2.me/submissions/6a93fb42-9c03-4cd2-9baa-c4926fca17fd

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other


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
theorem _root_.solution (hdig : I.NoDigon) {x y : V} (hx : x ∈ I.W) (hy : y ∈ I.W)
    (hxy : x ≠ y) : ((I.M.cut {x}).filter fun e => other I.M x e = y).card ≤ 1 := by
  rw [card_le_one]
  intro e1 he1 e2 he2
  by_contra hne
  rw [mem_filter] at he1 he2
  have h1 := (ends_other he1.1).1
  have h2 := (ends_other he2.1).1
  rw [he1.2] at h1
  rw [he2.2] at h2
  exact hdig e1 e2 hne x hx y hy hxy h1 h2
end ThreeFlow.Inst
