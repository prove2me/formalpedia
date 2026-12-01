-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.ends_J
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:27.354519+00:00
-- url     : https://prove2.me/submissions/045255a5-060b-4589-8a2b-eca8febe4137

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_8b.hex_39.Thm_ThreeFlow_Ends_eq_or_eq
public import Theorems.hex_cf.hex_16.Thm_ThreeFlow_Ends_of_src_tgt
public import Theorems.hex_23.hex_dd.Thm_ThreeFlow_Ends_of_lift
public import Theorems.hex_2e.hex_29.Thm_ThreeFlow_Inst_Ends_mem_S
public import Theorems.hex_d4.hex_59.Thm_ThreeFlow_Inst_FortyData_ends_p2
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_f4.hex_4e.Thm_ThreeFlow_PairData_ends_lift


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
theorem _root_.solution (hI : I.Good) (hloop : ∀ e ∈ I.M.act, I.M.src e ≠ I.M.tgt e) {e : E}
    (he : e ∈ (I.forty u p1 q1 b1 p2 q2 b2).M.act) :
    (I.forty u p1 q1 b1 p2 q2 b2).M.src e ∈ I.S.erase u ∧
      (I.forty u p1 q1 b1 p2 q2 b2).M.tgt e ∈ I.S.erase u := by
  have hE : Ends (I.forty u p1 q1 b1 p2 q2 b2).M e
      ((I.forty u p1 q1 b1 p2 q2 b2).M.src e) ((I.forty u p1 q1 b1 p2 q2 b2).M.tgt e) :=
    Ends.of_src_tgt he
  set x := (I.forty u p1 q1 b1 p2 q2 b2).M.src e
  set y := (I.forty u p1 q1 b1 p2 q2 b2).M.tgt e
  have key : ∀ {c d : V}, c ∈ I.S → d ∈ I.S → c ≠ u → d ≠ u → (x = c ∨ x = d) →
      (y = c ∨ y = d) → x ∈ I.S.erase u ∧ y ∈ I.S.erase u := by
    intro c d hc hd hcu hdu hx hy
    constructor
    · rcases hx with h | h <;> rw [h] <;> exact mem_erase.mpr ⟨by assumption, by assumption⟩
    · rcases hy with h | h <;> rw [h] <;> exact mem_erase.mpr ⟨by assumption, by assumption⟩
  by_cases h2 : e = p2
  · subst h2
    have h := hF.h2.ends_lift
    exact key (Ends.mem_S hI hF.ends_p2).2 (mem_W.mp hF.hb2).2 (Ne.symm hF.h2.hua)
      (Ne.symm hF.h2.hub) (h.eq_or_eq hE) (h.eq_or_eq hE.symm)
  have hE1 := hE.of_lift h2
  by_cases h1 : e = p1
  · subst h1
    have h := hF.h1.ends_lift
    exact key (Ends.mem_S hI hF.h1.hp).2 (mem_W.mp hF.hb1).2 (Ne.symm hF.h1.hua)
      (Ne.symm hF.h1.hub) (h.eq_or_eq hE1) (h.eq_or_eq hE1.symm)
  have hE0 := hE1.of_lift h1
  have hq2 : e ≠ q2 := ne_of_mem_erase he
  have hq1 : e ≠ q1 := ne_of_mem_erase (mem_of_mem_erase he)
  have hnot : ∀ w, Ends I.M e u w → False := by
    intro w hw
    have hne : u ≠ w := by
      intro h
      subst h
      rcases hw.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact hloop e hw.1 (by rw [h3, h4])
    rcases hF.hcov e (hw.mem_cut hne) with h | h | h | h
    · exact h1 h
    · exact hq1 h
    · exact h2 h
    · exact hq2 h
  have hS := Ends.mem_S hI hE0
  refine key hS.1 hS.2 (fun h => hnot y (h ▸ hE0)) (fun h => hnot x (h ▸ hE0.symm))
    (Or.inl rfl) (Or.inr rfl)
end ThreeFlow.Inst.FortyData
