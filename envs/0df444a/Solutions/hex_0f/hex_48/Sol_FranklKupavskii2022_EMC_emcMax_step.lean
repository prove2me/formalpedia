-- Prove2me | solution 1 for FranklKupavskii2022.EMC.emcMax_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:40.301622+00:00
-- url     : https://prove2.me/submissions/210a1729-e865-453f-876a-d449874cae7a

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Theorems.hex_3f.hex_4a.Thm_FranklKupavskii2022_EMC_initial_family_exists

open FranklKupavskii2022.EMC


theorem emb_le_emcMax (n k s : ℕ) (G : Finset (Finset ℕ))
    (hG : G ⊆ (Finset.Icc 1 n).powersetCard k) (hν : matchingNumber G ≤ s) :
    G.card ≤ emcMax n k s := by
  unfold emcMax
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hG, hν⟩)

theorem emb_matching_card_le (F M : Finset (Finset ℕ)) (hMF : M ⊆ F)
    (hM : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) : M.card ≤ matchingNumber F := by
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMF, hM⟩)

theorem emb_matchingNumber_le (F : Finset (Finset ℕ)) (b : ℕ)
    (h : ∀ M ⊆ F, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ b) :
    matchingNumber F ≤ b := by
  unfold matchingNumber
  apply Finset.sup_le
  intro M hM
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact h M hM.1 hM.2

theorem emb_emcMax_le (n k s b : ℕ)
    (h : ∀ G ⊆ (Finset.Icc 1 n).powersetCard k, matchingNumber G ≤ s → G.card ≤ b) :
    emcMax n k s ≤ b := by
  unfold emcMax
  apply Finset.sup_le
  intro G hG
  rw [Finset.mem_filter, Finset.mem_powerset] at hG
  exact h G hG.1 hG.2


theorem emb_sort (G : Finset ℕ) : ∀ y x : ℕ, y < x → y ∉ G → x ∉ G →
    List.Forall₂ (· ≤ ·) (insert y G).sort (insert x G).sort := by
  induction G using Finset.induction_on_min with
  | empty =>
    intro y x hyx _ _
    simp [Finset.sort_singleton, hyx.le]
  | insert a G' ha ih =>
    intro y x hyx hy hx
    simp only [Finset.mem_insert, not_or] at hy hx
    obtain ⟨hya, hyG⟩ := hy
    obtain ⟨hxa, hxG⟩ := hx
    have haG : a ∉ G' := fun h => lt_irrefl a (ha a h)
    rcases lt_or_gt_of_ne hya with hlt | hlt
    · have e1 : (insert y (insert a G')).sort = y :: (insert a G').sort := by
        apply Finset.sort_insert
        · intro b hb
          rcases Finset.mem_insert.1 hb with hb | hb
          · rw [hb]; exact hlt.le
          · exact (hlt.trans (ha b hb)).le
        · simp [hya, hyG]
      rw [e1]
      rcases lt_or_gt_of_ne hxa with hxlt | hxlt
      · have e2 : (insert x (insert a G')).sort = x :: (insert a G').sort := by
          apply Finset.sort_insert
          · intro b hb
            rcases Finset.mem_insert.1 hb with hb | hb
            · rw [hb]; exact hxlt.le
            · exact (hxlt.trans (ha b hb)).le
          · simp [hxa, hxG]
        rw [e2]
        exact List.Forall₂.cons hyx.le (List.forall₂_refl _)
      · have e2 : (insert x (insert a G')).sort = a :: (insert x G').sort := by
          rw [Finset.insert_comm]
          apply Finset.sort_insert
          · intro b hb
            rcases Finset.mem_insert.1 hb with hb | hb
            · rw [hb]; exact hxlt.le
            · exact (ha b hb).le
          · simp [Ne.symm hxa, haG]
        rw [e2]
        exact List.Forall₂.cons hlt.le (ih a x hxlt haG hxG)
    · have hax : a < x := hlt.trans hyx
      have e1 : (insert y (insert a G')).sort = a :: (insert y G').sort := by
        rw [Finset.insert_comm]
        apply Finset.sort_insert
        · intro b hb
          rcases Finset.mem_insert.1 hb with hb | hb
          · rw [hb]; exact hlt.le
          · exact (ha b hb).le
        · simp [Ne.symm hya, haG]
      have e2 : (insert x (insert a G')).sort = a :: (insert x G').sort := by
        rw [Finset.insert_comm]
        apply Finset.sort_insert
        · intro b hb
          rcases Finset.mem_insert.1 hb with hb | hb
          · rw [hb]; exact hax.le
          · exact (ha b hb).le
        · simp [Ne.symm hxa, haG]
      rw [e1, e2]
      exact List.Forall₂.cons le_rfl (ih y x hyx hyG hxG)

theorem emb_disj_insert (a b : ℕ) (G H : Finset ℕ) (hGH : Disjoint G H) (hab : a ≠ b)
    (haH : a ∉ H) (hbG : b ∉ G) : Disjoint (insert a G) (insert b H) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_insert.mp hx1 with h1 | h1 <;> rcases Finset.mem_insert.mp hx2 with h2 | h2
  · exact hab (h1.symm.trans h2)
  · exact haH (h1 ▸ h2)
  · exact hbG (h2 ▸ h1)
  · exact Finset.disjoint_left.mp hGH h1 h2

/-- The core: s+1 disjoint sets in the link of `n` give s+1 disjoint sets in `F`. -/
theorem emb_link_matching (n k s : ℕ) (hk : 1 ≤ k) (hn : (s + 1) * k ≤ n)
    (F : Finset (Finset ℕ)) (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) (hinit : IsInitial n k F)
    (M : Finset (Finset ℕ)) (hM : M ⊆ (F.filter (fun A => n ∈ A)).image (fun A => A.erase n))
    (hdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) (hcard : M.card = s + 1) :
    s + 1 ≤ matchingNumber F := by
  classical
  -- facts about members of M
  have hmem : ∀ G ∈ M, insert n G ∈ F ∧ G ⊆ Finset.Icc 1 (n - 1) ∧ G.card = k - 1 ∧ n ∉ G := by
    intro G hG
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hM hG)
    rw [Finset.mem_filter] at hA
    have hA' := Finset.mem_powersetCard.mp (hF hA.1)
    refine ⟨by rw [Finset.insert_erase hA.2]; exact hA.1, ?_, ?_, Finset.notMem_erase _ _⟩
    · intro x hx
      have hxn := Finset.ne_of_mem_erase hx
      have := Finset.mem_Icc.mp (hA'.1 (Finset.mem_of_mem_erase hx))
      rw [Finset.mem_Icc]; omega
    · rw [Finset.card_erase_of_mem hA.2, hA'.2]
  have hMne : M.Nonempty := by rw [← Finset.card_pos, hcard]; omega
  obtain ⟨G₀, hG₀⟩ := hMne
  set M' := M.erase G₀ with hM'
  have hM'card : M'.card = s := by rw [Finset.card_erase_of_mem hG₀, hcard]; rfl
  set U := M.biUnion id with hU
  set R := Finset.Icc 1 (n - 1) \ U with hR
  have hUcard : U.card ≤ (s + 1) * (k - 1) := by
    calc U.card ≤ ∑ G ∈ M, (id G).card := Finset.card_biUnion_le
      _ = ∑ G ∈ M, (k - 1) := Finset.sum_congr rfl (fun G hG => (hmem G hG).2.2.1)
      _ = (s + 1) * (k - 1) := by rw [Finset.sum_const, hcard, smul_eq_mul]
  have hUsub : U ⊆ Finset.Icc 1 (n - 1) := by
    intro x hx
    obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
    exact (hmem G hG).2.1 hxG
  have hRcard : s ≤ R.card := by
    rw [hR, Finset.card_sdiff_of_subset hUsub, Nat.card_Icc]
    have : (s + 1) * (k - 1) + s + 1 ≤ n := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
    omega
  have hemb : Nonempty (↥M' ↪ ↥R) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe]; omega)
  obtain ⟨e⟩ := hemb
  have heR : ∀ G : ↥M', ((e G : ℕ) ∈ Finset.Icc 1 (n - 1)) ∧ (e G : ℕ) ∉ U := by
    intro G
    have h2 : (e G : ℕ) ∈ Finset.Icc 1 (n - 1) \ U := (e G).2
    exact Finset.mem_sdiff.mp h2
  have hGM : ∀ G : ↥M', (G : Finset ℕ) ∈ M := fun G => Finset.mem_of_mem_erase G.2
  have hGne : ∀ G : ↥M', (G : Finset ℕ) ≠ G₀ := fun G => Finset.ne_of_mem_erase G.2
  have hsubU : ∀ G ∈ M, G ⊆ U := fun G hG x hx => Finset.mem_biUnion.mpr ⟨G, hG, hx⟩
  let f : ↥M' → Finset ℕ := fun G => insert (e G : ℕ) (G : Finset ℕ)
  let N : Finset (Finset ℕ) := Finset.univ.image f ∪ {insert n G₀}
  have heG : ∀ G : ↥M', ∀ H ∈ M, (e G : ℕ) ∉ H := fun G H hH h => (heR G).2 (hsubU H hH h)
  have hfinj : Function.Injective f := by
    intro G H hGH
    have h1 : (G : Finset ℕ) = H := by
      have hG : (f G) ∩ U = G := by
        simp only [f, Finset.insert_inter_of_notMem (heR G).2]
        exact Finset.inter_eq_left.mpr (hsubU G (hGM G))
      have hH : (f H) ∩ U = H := by
        simp only [f, Finset.insert_inter_of_notMem (heR H).2]
        exact Finset.inter_eq_left.mpr (hsubU H (hGM H))
      rw [← hG, ← hH, hGH]
    exact Subtype.ext h1
  have hn_notin : ∀ G : ↥M', n ∉ f G := by
    intro G h
    rcases Finset.mem_insert.mp h with h | h
    · have := Finset.mem_Icc.mp (heR G).1; omega
    · exact (hmem G (hGM G)).2.2.2 h
  have hNcard : N.card = s + 1 := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
      Fintype.card_coe, hM'card, Finset.card_singleton]
    rw [Finset.disjoint_singleton_right]
    intro h
    obtain ⟨G, _, hG⟩ := Finset.mem_image.mp h
    exact hn_notin G (by rw [hG]; exact Finset.mem_insert_self _ _)
  have hNF : N ⊆ F := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hGF, hGsub, hGc, hnG⟩ := hmem G (hGM G)
      have heGG : (e G : ℕ) ∉ (G : Finset ℕ) := heG G G (hGM G)
      have hlt : (e G : ℕ) < n := by have := Finset.mem_Icc.mp (heR G).1; omega
      refine hinit _ ?_ _ hGF ?_
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hx | hx
          · rw [hx]; have := Finset.mem_Icc.mp (heR G).1; rw [Finset.mem_Icc]; omega
          · have := Finset.mem_Icc.mp (hGsub hx); rw [Finset.mem_Icc]; omega
        · rw [Finset.card_insert_of_notMem heGG, hGc]; omega
      · refine ⟨emb_sort _ _ _ hlt heGG hnG, ?_⟩
        intro h
        have : n ∈ f G := by rw [h]; exact Finset.mem_insert_self _ _
        exact hn_notin G this
    · rw [Finset.mem_singleton.mp hA]; exact (hmem G₀ hG₀).1
  have hNdisj : ∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B := by
    have key : ∀ G : ↥M', Disjoint (f G) (insert n G₀) := by
      intro G
      apply emb_disj_insert _ _ _ _ (hdisj _ (hGM G) _ hG₀ (hGne G))
      · have := Finset.mem_Icc.mp (heR G).1; omega
      · exact heG G G₀ hG₀
      · exact (hmem G (hGM G)).2.2.2
    intro A hA B hB hAB
    rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hB
      have hGH : G ≠ H := fun h => hAB (by rw [h])
      have hGH' : (G : Finset ℕ) ≠ H := fun h => hGH (Subtype.ext h)
      apply emb_disj_insert _ _ _ _ (hdisj _ (hGM G) _ (hGM H) hGH')
      · intro h; exact hGH (e.injective (Subtype.ext h))
      · exact heG G H (hGM H)
      · exact heG H G (hGM G)
    · obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.mem_singleton.mp hB]; exact key G
    · obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.mem_singleton.mp hA]; exact (key G).symm
    · exact absurd ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm) hAB
  rw [← hNcard]
  exact emb_matching_card_le F N hNF hNdisj

theorem emb_attained (n k s : ℕ) :
    ∃ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k ∧ IsInitial n k F ∧
      matchingNumber F ≤ s ∧ F.card = emcMax n k s := by
  have hne : (((Finset.Icc 1 n).powersetCard k).powerset.filter
      (fun F => matchingNumber F ≤ s)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    unfold matchingNumber; simp
  obtain ⟨F, hF, hFeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  obtain ⟨F', hF', hinit, hcard, hν⟩ := initial_family_exists n k F hF.1
  refine ⟨F', hF', hinit, le_trans hν hF.2, ?_⟩
  unfold emcMax; rw [hFeq, hcard]

theorem solution (n k s : ℕ) (hk : 1 ≤ k) (hn : (s + 1) * k ≤ n) :
    emcMax n k s ≤ emcMax (n - 1) k s + emcMax (n - 1) (k - 1) s := by
  classical
  obtain ⟨F, hF, hinit, hν, hcard⟩ := emb_attained n k s
  rw [← hcard, ← Finset.card_filter_add_card_filter_not (s := F) (fun A => n ∈ A), add_comm]
  have hmono : ∀ G ⊆ F, matchingNumber G ≤ s := by
    intro G hG
    exact le_trans (emb_matchingNumber_le G _ (fun M hM hd => emb_matching_card_le F M
      (hM.trans hG) hd)) hν
  apply add_le_add
  · apply emb_le_emcMax _ _ _ _ _ (hmono _ (Finset.filter_subset _ _))
    intro A hA
    rw [Finset.mem_filter] at hA
    have hA' := Finset.mem_powersetCard.mp (hF hA.1)
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, hA'.2⟩
    have := Finset.mem_Icc.mp (hA'.1 hx)
    have hxn : x ≠ n := fun h => hA.2 (h ▸ hx)
    rw [Finset.mem_Icc]; omega
  · have hinj : Set.InjOn (fun A : Finset ℕ => A.erase n) ↑(F.filter (fun A => n ∈ A)) := by
      intro A hA B hB hAB
      have hA2 := (Finset.mem_filter.mp hA).2
      have hB2 := (Finset.mem_filter.mp hB).2
      simp only at hAB
      rw [← Finset.insert_erase hA2, ← Finset.insert_erase hB2, hAB]
    rw [← Finset.card_image_of_injOn hinj]
    apply emb_le_emcMax
    · intro G hG
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hG
      rw [Finset.mem_filter] at hA
      have hA' := Finset.mem_powersetCard.mp (hF hA.1)
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem hA.2, hA'.2]⟩
      have hxn := Finset.ne_of_mem_erase hx
      have := Finset.mem_Icc.mp (hA'.1 (Finset.mem_of_mem_erase hx))
      rw [Finset.mem_Icc]; omega
    · apply emb_matchingNumber_le
      intro M hM hd
      by_contra hlt
      push Not at hlt
      obtain ⟨M₀, hM₀, hM₀c⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ M.card by omega)
      have := emb_link_matching n k s hk hn F hF hinit M₀ (hM₀.trans hM)
        (fun A hA B hB hAB => hd A (hM₀ hA) B (hM₀ hB) hAB) hM₀c
      omega
