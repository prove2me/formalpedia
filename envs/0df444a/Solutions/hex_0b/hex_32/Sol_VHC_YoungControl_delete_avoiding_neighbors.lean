-- Prove2me | solution 1 for VHC.YoungControl.delete_avoiding_neighbors
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:15:06.675556+00:00
-- url     : https://prove2.me/submissions/08a653d3-767c-40a5-9d55-d12314997373

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

open VHC Finset

private theorem insert_independent {S T I : Finset ℕ} {E : List (ℕ × ℕ)} {v : ℕ}
    (hST : S ⊆ T) (hv : v ∈ T) (hl : Loopless E) (hi : IsIndependent S E I)
    (hn : ∀ u ∈ I, (v,u) ∉ E ∧ (u,v) ∉ E) : IsIndependent T E (insert v I) := by
  refine ⟨insert_subset hv (hi.1.trans hST),?_⟩
  rintro ⟨x,y⟩ he ⟨hx,hy⟩
  change x ∈ insert v I at hx
  change y ∈ insert v I at hy
  rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
  · exact hl _ he (hx.trans hy.symm)
  · exact (hn y hy).1 (hx ▸ he)
  · exact (hn x hx).2 (hy ▸ he)
  · exact hi.2 _ he ⟨hx,hy⟩

theorem solution (V : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    ISMemberDelete (V,E,k,v) ↔ Loopless E ∧ v ∈ V ∧
      ∃ W : Finset ℕ, W ⊆ V.toFinset ∧ W.card ≤ k ∧ ∃ I,
        IsIndependent (V.toFinset \ W) E I ∧
        (∀ u ∈ I, (v,u) ∉ E ∧ (u,v) ∉ E) ∧
        ∀ J, IsIndependent (V.toFinset \ W) E J → J.card ≤ I.card := by
  constructor
  · rintro ⟨hl,hv,W,hw,hk,I,hi,hm,hmax⟩
    exact ⟨hl,hv,W,hw,hk,I,hi,fun u hu =>
      ⟨fun e => hi.2 _ e ⟨hm,hu⟩, fun e => hi.2 _ e ⟨hu,hm⟩⟩,hmax⟩
  · rintro ⟨hl,hv,W,hw,hk,I,hi,hn,hmax⟩
    have hV : v ∈ V.toFinset := List.mem_toFinset.mpr hv
    by_cases hdel : v ∈ W
    · let T := V.toFinset \ W.erase v
      have hST : V.toFinset \ W ⊆ T := by
        intro i h
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun he => (mem_sdiff.mp h).2 (mem_of_mem_erase he)⟩
      have hT : v ∈ T := mem_sdiff.mpr ⟨hV,notMem_erase _ _⟩
      have hnot : v ∉ I := fun h => (mem_sdiff.mp (hi.1 h)).2 hdel
      refine ⟨hl,hv,W.erase v,(erase_subset _ _).trans hw,
        (card_le_card (erase_subset _ _)).trans hk,insert v I,
        insert_independent hST hT hl hi hn,mem_insert_self ..,?_⟩
      intro J hj
      have hsub : J.erase v ⊆ V.toFinset \ W := by
        intro i h
        have hm := mem_sdiff.mp (hj.1 (mem_of_mem_erase h))
        exact mem_sdiff.mpr ⟨hm.1, fun hiw => hm.2 (mem_erase.mpr ⟨(mem_erase.mp h).1,hiw⟩)⟩
      have hJ := hmax (J.erase v) ⟨hsub, fun e he hh =>
        hj.2 e he ⟨mem_of_mem_erase hh.1, mem_of_mem_erase hh.2⟩⟩
      rw [card_insert_of_notMem hnot]
      by_cases hm : v ∈ J
      · have hcard := card_erase_add_one hm
        omega
      · simpa [erase_eq_of_notMem hm] using hJ.trans (Nat.le_succ _)
    · have hT : v ∈ V.toFinset \ W := mem_sdiff.mpr ⟨hV,hdel⟩
      refine ⟨hl,hv,W,hw,hk,insert v I,insert_independent (fun _ h => h) hT hl hi hn,
        mem_insert_self ..,fun J hJ => (hmax J hJ).trans ?_⟩
      exact card_le_card (subset_insert _ _)
