-- Prove2me | solution 1 for FranklKupavskii2022.EMC.emcMax_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:38.895801+00:00
-- url     : https://prove2.me/submissions/1894a2b5-ba70-48db-b6f7-085983bf567a

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax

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


theorem emb_lower_card (n k s : ℕ) (hs : s ≤ n) :
    (((Finset.Icc 1 n).powersetCard k).filter (fun B => (B ∩ Finset.Icc 1 s).Nonempty)).card
      = n.choose k - (n - s).choose k := by
  have hneg : ((Finset.Icc 1 n).powersetCard k).filter (fun B => ¬ (B ∩ Finset.Icc 1 s).Nonempty)
      = (Finset.Icc (s + 1) n).powersetCard k := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨⟨hB, hk⟩, he⟩
      refine ⟨fun x hx => ?_, hk⟩
      have h1 := Finset.mem_Icc.mp (hB hx)
      rw [Finset.mem_Icc]
      refine ⟨?_, h1.2⟩
      by_contra hc
      have : x ∈ B ∩ Finset.Icc 1 s := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨h1.1, by omega⟩⟩
      rw [he] at this; simp at this
    · rintro ⟨hB, hk⟩
      refine ⟨⟨fun x hx => ?_, hk⟩, ?_⟩
      · have := Finset.mem_Icc.mp (hB hx); rw [Finset.mem_Icc]; omega
      · ext x
        simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro hx h1 h2
        have := Finset.mem_Icc.mp (hB hx); omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 n).powersetCard k) (fun B => (B ∩ Finset.Icc 1 s).Nonempty)
  rw [hneg, Finset.card_powersetCard, Finset.card_powersetCard, Nat.card_Icc, Nat.card_Icc] at htot
  have : n + 1 - (s + 1) = n - s := by omega
  rw [this, Nat.add_sub_cancel] at htot
  omega

theorem solution (n k s : ℕ) (hs : s ≤ n) :
    n.choose k - (n - s).choose k ≤ emcMax n k s := by
  rw [← emb_lower_card n k s hs]
  apply emb_le_emcMax _ _ _ _ (Finset.filter_subset _ _)
  apply emb_matchingNumber_le
  intro M hM hdisj
  classical
  have hne : ∀ B ∈ M, (B ∩ Finset.Icc 1 s).Nonempty := fun B hB => (Finset.mem_filter.mp (hM hB)).2
  let f : Finset ℕ → ℕ := fun B => if h : (B ∩ Finset.Icc 1 s).Nonempty then (B ∩ Finset.Icc 1 s).min' h else 0
  have hf : ∀ B ∈ M, f B ∈ B ∩ Finset.Icc 1 s := by
    intro B hB
    simp only [f, dif_pos (hne B hB)]
    exact Finset.min'_mem _ _
  calc M.card ≤ (Finset.Icc 1 s).card := by
        apply Finset.card_le_card_of_injOn f
        · intro B hB; exact (Finset.mem_inter.mp (hf B hB)).2
        · intro A hA B hB hAB
          by_contra hne'
          have := hdisj A hA B hB hne'
          have ha := (Finset.mem_inter.mp (hf A hA)).1
          have hb := (Finset.mem_inter.mp (hf B hB)).1
          rw [hAB] at ha
          exact Finset.disjoint_left.mp this ha hb
    _ = s := by simp
