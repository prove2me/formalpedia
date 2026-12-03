-- Prove2me | solution 1 for LinearPathTuran.Exact.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:57:07.23166+00:00
-- url     : https://prove2.me/submissions/59ea9bbc-cc3c-481b-928b-179fefe1764d

import Mathlib
import Definitions.hex_6e.hex_7c.Def_LinearPathTuran_Exact_DeltaSystem

open Finset LinearPathTuran.Exact

theorem lemma_4_2_aux (k q : ℕ) (hk : 2 ≤ k) {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hq : #H.edgeFinset = q) (𝓕 : Finset (Finset (Fin n)))
    (hU : 𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k) (hHL : H ≤ kernelGraph 𝓕 (k * q))
    (S : Finset (Sym2 (Fin n))) :
    S ⊆ H.edgeFinset → ∃ f : Sym2 (Fin n) → Finset (Fin n),
      (∀ e ∈ S, f e ∈ 𝓕 ∧ e.toFinset ⊆ f e ∧ ∀ z ∈ f e, z ∈ e ∨ z ∉ H.support) ∧
      (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (f e \ e.toFinset) (f e' \ e'.toFinset)) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert e S heS ih =>
    intro hsub
    obtain ⟨f, hf1, hf2⟩ := ih (fun a ha => hsub (mem_insert_of_mem ha))
    have heE : e ∈ H.edgeFinset := hsub (mem_insert_self _ _)
    induction e using Sym2.ind with
    | h x y =>
    have hxy : H.Adj x y := by simpa using heE
    obtain ⟨-, 𝒮, h𝒮F, h𝒮card, h𝒮A, h𝒮I⟩ := hHL hxy
    set B : Finset (Fin n) := (H.edgeFinset.erase s(x, y)).biUnion Sym2.toFinset ∪
      S.biUnion (fun e' => f e' \ e'.toFinset) with hB
    have hSq : #S + 1 ≤ q := by
      rw [← hq, ← card_insert_of_notMem heS]; exact card_le_card hsub
    have hEr : #(H.edgeFinset.erase s(x, y)) + 1 = q := by
      rw [card_erase_of_mem heE, ← hq]
      have : 0 < #H.edgeFinset := card_pos.mpr ⟨_, heE⟩
      omega
    have hB1 : #((H.edgeFinset.erase s(x, y)).biUnion Sym2.toFinset) ≤
        #(H.edgeFinset.erase s(x, y)) * 2 := by
      refine card_biUnion_le.trans ?_
      refine sum_le_card_nsmul _ _ _ (fun e' _ => ?_)
      rw [Sym2.card_toFinset]; split_ifs <;> omega
    have hB2 : #(S.biUnion (fun e' => f e' \ e'.toFinset)) ≤ #S * (k - 2) := by
      refine card_biUnion_le.trans ?_
      refine sum_le_card_nsmul _ _ _ (fun e' he' => ?_)
      obtain ⟨hF, hsubF, -⟩ := hf1 e' he'
      have hk' : #(f e') = k := (mem_powersetCard.mp (hU hF)).2
      have hd : ¬ e'.IsDiag := H.not_isDiag_of_mem_edgeSet
        (SimpleGraph.mem_edgeFinset.mp (hsub (mem_insert_of_mem he')))
      rw [card_sdiff_of_subset hsubF, hk', Sym2.card_toFinset_of_not_isDiag _ hd]
    have hBc : #B < k * q := by
      have := card_union_le ((H.edgeFinset.erase s(x, y)).biUnion Sym2.toFinset)
        (S.biUnion (fun e' => f e' \ e'.toFinset))
      have h3 : #S * (k - 2) ≤ (q - 1) * (k - 2) := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      simp only [Nat.add_sub_cancel] at h3 hB2
      have : #(H.edgeFinset.erase s(x, y)) = q' := by omega
      rw [hB]
      nlinarith
    -- a petal whose new vertices avoid B: B has fewer than kq vertices, each in at most one petal
    obtain ⟨G, hG𝒮, hGB⟩ : ∃ G ∈ 𝒮, Disjoint (G \ {x, y}) B := by
      by_contra hcon
      push Not at hcon
      have hpd : (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint (fun G => (G \ {x, y}) ∩ B) := by
        intro G hG G' hG' hne
        simp only [Function.onFun]
        rw [disjoint_left]
        intro z hz hz'
        have h1 := h𝒮I G hG G' hG' hne
        have : z ∈ G ∩ G' := mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,
          (mem_sdiff.mp (mem_inter.mp hz').1).1⟩
        rw [h1] at this
        exact (mem_sdiff.mp (mem_inter.mp hz).1).2 this
      have h1 : #𝒮 ≤ ∑ G ∈ 𝒮, #((G \ {x, y}) ∩ B) := by
        rw [card_eq_sum_ones]
        refine sum_le_sum (fun G hG => ?_)
        obtain ⟨z, hz⟩ := not_disjoint_iff.mp (hcon G hG)
        exact card_pos.mpr ⟨z, mem_inter.mpr ⟨hz.1, hz.2⟩⟩
      rw [← card_biUnion hpd] at h1
      have h2 : #(𝒮.biUnion (fun G => (G \ {x, y}) ∩ B)) ≤ #B :=
        card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_right))
      omega
    have hGF : G ∈ 𝓕 := h𝒮F hG𝒮
    have hxyG : ({x, y} : Finset (Fin n)) ⊆ G := h𝒮A G hG𝒮
    have hfB : ∀ e' ∈ S, f e' \ e'.toFinset ⊆ B := fun e' he' =>
      subset_union_right.trans' (subset_biUnion_of_mem (fun e' => f e' \ e'.toFinset) he')
    have hne : ∀ e' ∈ S, e' ≠ s(x, y) := fun e' he' h => heS (h ▸ he')
    refine ⟨Function.update f s(x, y) G, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · simp only [Function.update_self, Sym2.toFinset_mk_eq]
        refine ⟨hGF, hxyG, fun z hz => ?_⟩
        by_cases hzxy : z ∈ ({x, y} : Finset (Fin n))
        · left; simpa using hzxy
        · right
          rintro ⟨w, hw⟩
          have hzw : s(z, w) ∈ H.edgeFinset.erase s(x, y) := by
            refine mem_erase.mpr ⟨?_, by simpa using hw⟩
            rintro h
            apply hzxy
            have : z ∈ s(x, y) := h ▸ Sym2.mem_mk_left z w
            simpa using this
          have : z ∈ B := mem_union_left _ (mem_biUnion.mpr ⟨_, hzw, by simp⟩)
          exact disjoint_left.mp hGB (mem_sdiff.mpr ⟨hz, hzxy⟩) this
      · rw [Function.update_of_ne (hne e he)]
        exact hf1 e he
    · intro e he e' he' hee'
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp he' with rfl | he'
      · exact absurd rfl hee'
      · rw [Function.update_self, Function.update_of_ne (hne e' he'), Sym2.toFinset_mk_eq]
        exact hGB.mono_right (hfB e' he')
      · rw [Function.update_self, Function.update_of_ne (hne e he), Sym2.toFinset_mk_eq]
        exact (hGB.mono_right (hfB e he)).symm
      · rw [Function.update_of_ne (hne e he), Function.update_of_ne (hne e' he')]
        exact hf2 e he e' he' hee'

theorem solution (k q : ℕ) (hk : 2 ≤ k) {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hq : #H.edgeFinset = q) (𝓕 : Finset (Finset (Fin n)))
    (hU : 𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k) (hHL : H ≤ kernelGraph 𝓕 (k * q)) :
    ContainsBlowupOn 𝓕 H := by
  obtain ⟨f, hf1, hf2⟩ := lemma_4_2_aux k q hk H hq 𝓕 hU hHL H.edgeFinset subset_rfl
  refine ⟨fun x y => f s(x, y), fun x y hxy => ?_, fun x y x' y' hxy hxy' hne => ?_⟩
  · have he : s(x, y) ∈ H.edgeFinset := by simpa using hxy
    obtain ⟨hF, hsub, hz⟩ := hf1 _ he
    rw [Sym2.toFinset_mk_eq] at hsub
    refine ⟨show f s(x, y) = f s(y, x) by rw [Sym2.eq_swap], hF, hsub (by simp), hsub (by simp), fun z hzF => ?_⟩
    rcases hz z hzF with h | h
    · rcases Sym2.mem_iff.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · have h := hf2 _ (by simpa using hxy) _ (by simpa using hxy') hne
    simpa only [Sym2.toFinset_mk_eq] using h
