-- Prove2me | solution 1 for GraphBlocks.blockCutGraph_not_reachable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:34:28.204255+00:00
-- url     : https://prove2.me/submissions/50b29c1a-8eba-45d0-b5d8-f5f411f7f704

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_cb.hex_c7.Thm_GraphBlocks_IsNonseparable_sconn_diff
public import Theorems.hex_49.hex_27.Thm_GraphBlocks_IsBlock_exists_ne
public import Theorems.hex_14.hex_19.Thm_GraphBlocks_not_rtg_of_blocks
public import Theorems.hex_ca.hex_e1.Thm_GraphBlocks_isCutVertex_iff
public import Theorems.hex_89.hex_75.Thm_GraphBlocks_blockCutGraph_adj_inl_inr
public import Theorems.hex_c8.hex_3d.Thm_GraphBlocks_blockCutGraph_not_adj_inl_inl
public import Theorems.hex_6d.hex_9e.Thm_GraphBlocks_blockCutGraph_not_adj_inr_inr
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_dc.hex_e5.Thm_ErdosRubinTaylor_rtg_mono
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] (B : {B : Set V // IsBlock G B})
    (c : {v : V // IsCutVertex G v}) (hcB : c.1 ∈ B.1) :
    ¬ ((blockCutGraph G).deleteEdges {s(Sum.inl B, Sum.inr c)}).Reachable
      (Sum.inl B) (Sum.inr c) := by
  let R : V → Prop := fun y => ∃ b ∈ B.1, b ≠ c.1 ∧ Relation.ReflTransGen (adjIn G {c.1}ᶜ) b y
  let f : ({B : Set V // IsBlock G B} ⊕ {v : V // IsCutVertex G v}) → Prop := fun X =>
    match X with
    | Sum.inl D => ∃ y ∈ D.1, y ≠ c.1 ∧ R y
    | Sum.inr w => w.1 ≠ c.1 ∧ R w.1
  have hkey : ∀ (D : {B : Set V // IsBlock G B}) (w : {v : V // IsCutVertex G v}), w.1 ∈ D.1 →
      ¬ (D = B ∧ w = c) → (f (Sum.inl D) ↔ f (Sum.inr w)) := by
    intro D w hwD hne
    change (∃ y ∈ D.1, y ≠ c.1 ∧ R y) ↔ (w.1 ≠ c.1 ∧ R w.1)
    by_cases hwc : w.1 = c.1
    · have hDB : D.1 ≠ B.1 := fun h => hne ⟨Subtype.ext h, Subtype.ext hwc⟩
      simp only [hwc, ne_eq, not_true_eq_false, false_and, iff_false]
      rintro ⟨y, hyD, hyc, b, hbB, hbc, hby⟩
      exact not_rtg_of_blocks B.2 D.2 (Ne.symm hDB) hcB (hwc ▸ hwD) hbB hbc hyD hyc hby
    · constructor
      · rintro ⟨y, hyD, hyc, b, hbB, hbc, hby⟩
        refine ⟨hwc, b, hbB, hbc, hby.trans ?_⟩
        exact rtg_mono (fun x hx => hx.2)
          ((D.2.1.sconn_diff c.1 ⟨y, hyD, hyc⟩).rtg ⟨hyD, hyc⟩ ⟨hwD, hwc⟩)
      · rintro ⟨-, hR⟩
        exact ⟨w.1, hwD, hwc, hR⟩
  have hstep : ∀ X Y, ((blockCutGraph G).deleteEdges {s(Sum.inl B, Sum.inr c)}).Adj X Y →
      (f X ↔ f Y) := by
    intro X Y hXY
    rw [deleteEdges_adj] at hXY
    obtain ⟨hadj, hnot⟩ := hXY
    rcases X with D | w <;> rcases Y with D' | w'
    · exact absurd hadj (blockCutGraph_not_adj_inl_inl G D D')
    · exact hkey D w' ((blockCutGraph_adj_inl_inr G D w').1 hadj)
        (by rintro ⟨rfl, rfl⟩; exact hnot rfl)
    · exact (hkey D' w ((blockCutGraph_adj_inl_inr G D' w).1 hadj.symm)
        (by rintro ⟨rfl, rfl⟩; exact hnot Sym2.eq_swap)).symm
    · exact absurd hadj (blockCutGraph_not_adj_inr_inr G w w')
  have hreach : ∀ X Y, ((blockCutGraph G).deleteEdges {s(Sum.inl B, Sum.inr c)}).Reachable X Y →
      (f X ↔ f Y) := by
    rintro X Y ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hstep _ _ h).trans ih
  intro h
  have hfB : f (Sum.inl B) := by
    obtain ⟨B1, B2, hB1, hB2, h12, hc1, hc2⟩ := (isCutVertex_iff G c.1).1 c.2
    obtain ⟨B', hB', hne, hcB'⟩ : ∃ B', IsBlock G B' ∧ B.1 ≠ B' ∧ c.1 ∈ B' := by
      by_cases h1 : B.1 = B1
      · exact ⟨B2, hB2, h1 ▸ h12, hc2⟩
      · exact ⟨B1, hB1, h1, hc1⟩
    obtain ⟨b, hbB, hbc⟩ := B.2.exists_ne hB' hne hcB'
    exact ⟨b, hbB, hbc, b, hbB, hbc, .refl⟩
  exact ((hreach _ _ h).1 hfB).1 rfl
end GraphBlocks
