-- Prove2me | solution 1 for ThreeFlow.family_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:39:01.032667+00:00
-- url     : https://prove2.me/submissions/4b6c8ea0-ff50-4771-87ca-1ab458d86308

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Theorems.hex_e8.hex_2c.Thm_ThreeFlow_cut_empty
public import Theorems.hex_83.hex_48.Thm_ThreeFlow_cut_union_disjoint
public import Theorems.hex_56.hex_b3.Thm_ThreeFlow_ebtw_union_le
public import Theorems.hex_02.hex_84.Thm_ThreeFlow_cut_sdiff_le
public import Theorems.hex_e1.hex_a0.Thm_SixFlow_MG_Ev_empty
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod
public import Theorems.hex_90.hex_b0.Thm_ThreeFlow_ebtw_comm
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) {W : Finset V} (hW : (M.cut W).card = 5) {N : Finset E}
    (A : E → Finset V) (hAW : ∀ q ∈ N, A q ⊆ W) (hA6 : ∀ q ∈ N, (M.cut (A q)).card = 6)
    (hU : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → A q ∪ A q' = W)
    (hE : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → ebtw M (W \ A q) (W \ A q') = 0)
    (hR : ∀ q ∈ N, 5 ≤ (M.cut (W \ A q)).card) : N.card ≤ 4 := by
  by_contra hcon
  push Not at hcon
  set R : E → Finset V := fun q => W \ A q
  have hdisj : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → Disjoint (R q) (R q') := by
    intro q hq q' hq' hne
    rw [disjoint_left]
    intro w hw hw'
    have := hU q hq q' hq' hne
    have hwW : w ∈ W := (mem_sdiff.mp hw).1
    rw [← this, mem_union] at hwW
    rcases hwW with h | h
    · exact (mem_sdiff.mp hw).2 h
    · exact (mem_sdiff.mp hw').2 h
  -- the union of the complements, and the intersection of the sets
  have key : ∀ T ⊆ N, (M.cut (T.biUnion R)).card = ∑ q ∈ T, (M.cut (R q)).card ∧
      (M.cut (W \ T.biUnion R)).card ≤ 5 + T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [cut_empty, hW]
    | insert q T hqT ih =>
      intro hsub
      have hqN : q ∈ N := hsub (mem_insert_self _ _)
      have hTN : T ⊆ N := (subset_insert _ _).trans hsub
      obtain ⟨ih1, ih2⟩ := ih hTN
      have hdisjT : Disjoint (R q) (T.biUnion R) := by
        rw [disjoint_biUnion_right]
        intro t ht
        exact hdisj q hqN t (hTN ht) (fun h => hqT (h ▸ ht))
      have hbi : (insert q T).biUnion R = R q ∪ T.biUnion R := biUnion_insert
      constructor
      · rw [hbi, sum_insert hqT, ← ih1]
        have hc := cut_union_disjoint M hdisjT
        have he : ebtw M (R q) (T.biUnion R) = 0 := by
          rw [ebtw_comm]
          have : ∀ T' ⊆ T, ebtw M (T'.biUnion R) (R q) = 0 := by
            intro T'
            induction T' using Finset.induction_on with
            | empty => simp [ebtw]
            | insert t T' htT' ih' =>
              intro hT'
              rw [biUnion_insert]
              have h1 := ebtw_union_le M (R t) (T'.biUnion R) (R q)
              have h2 := hE t (hTN (hT' (mem_insert_self _ _))) q hqN
                (fun h => hqT (h ▸ hT' (mem_insert_self _ _)))
              have h3 := ih' ((subset_insert _ _).trans hT')
              change ebtw M (R t) (R q) = 0 at h2
              omega
          exact this T subset_rfl
        omega
      · rw [hbi, card_insert_of_notMem hqT]
        have hsplit : W \ (R q ∪ T.biUnion R) = (W \ T.biUnion R) ∩ A q := by
          ext w
          simp only [R, mem_sdiff, mem_union, mem_inter, not_or]
          constructor
          · rintro ⟨hw, h1, h2⟩
            exact ⟨⟨hw, h2⟩, by tauto⟩
          · rintro ⟨⟨hw, h2⟩, h1⟩
            exact ⟨hw, fun h => h.2 h1, h2⟩
        have hunion : (W \ T.biUnion R) ∪ A q = W := by
          ext w
          simp only [mem_union, mem_sdiff]
          constructor
          · rintro (⟨hw, -⟩ | hw)
            · exact hw
            · exact hAW q hqN hw
          · intro hw
            by_cases hwq : w ∈ A q
            · exact Or.inr hwq
            · left
              refine ⟨hw, fun h => ?_⟩
              rw [mem_biUnion] at h
              obtain ⟨t, ht, hwt⟩ := h
              exact disjoint_left.mp (hdisj q hqN t (hTN ht) (fun h => hqT (h ▸ ht)))
                (mem_sdiff.mpr ⟨hw, hwq⟩) hwt
        have hsub' := cut_card_submod M (W \ T.biUnion R) (A q)
        rw [hunion, hW, hA6 q hqN] at hsub'
        rw [hsplit]
        omega
  obtain ⟨k1, k2⟩ := key N subset_rfl
  have hbW : N.biUnion R ⊆ W := by
    intro w hw
    rw [mem_biUnion] at hw
    obtain ⟨q, -, hq⟩ := hw
    exact (mem_sdiff.mp hq).1
  have h3 := cut_sdiff_le M (show W \ N.biUnion R ⊆ W from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self hbW, hW] at h3
  have h4 : 5 * N.card ≤ ∑ q ∈ N, (M.cut (R q)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun q hq => hR q hq
  omega
end ThreeFlow
