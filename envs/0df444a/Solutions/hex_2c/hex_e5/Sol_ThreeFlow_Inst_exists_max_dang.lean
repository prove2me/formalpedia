-- Prove2me | solution 1 for ThreeFlow.Inst.exists_max_dang
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:46.614506+00:00
-- url     : https://prove2.me/submissions/74539161-4014-431d-98d0-d2b5a50f3cda

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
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
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
namespace ThreeFlow.Inst
theorem _root_.solution {a b : V} (h : ∃ B, Dang I x B ∧ a ∈ B ∧ b ∈ B) :
    ∃ B, Dang I x B ∧ a ∈ B ∧ b ∈ B ∧ ∀ B', Dang I x B' → B ⊆ B' → B' = B := by
  set T := (I.W.erase x).powerset.filter fun B => Dang I x B ∧ a ∈ B ∧ b ∈ B
  obtain ⟨B0, hB0⟩ := h
  have hT : T.Nonempty := ⟨B0, mem_filter.mpr ⟨mem_powerset.mpr hB0.1.1, hB0⟩⟩
  obtain ⟨m, hm⟩ := T.exists_maximal hT
  have hmT := (mem_filter.mp hm.1).2
  refine ⟨m, hmT.1, hmT.2.1, hmT.2.2, fun B' hB' hmB' => ?_⟩
  have hB'T : B' ∈ T :=
    mem_filter.mpr ⟨mem_powerset.mpr hB'.1, hB', hmB' hmT.2.1, hmB' hmT.2.2⟩
  exact (hm.eq_of_le hB'T hmB').symm
end ThreeFlow.Inst
