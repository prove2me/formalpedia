-- Prove2me | solution 2 for LefebvreVariations.steiner_quadruple_system_ten
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:47:26.901163+00:00
-- url     : https://prove2.me/submissions/1c802758-0be8-4303-af52-ee504a7acd7b

import Mathlib
import Definitions.hex_f6.hex_d5.Def_SteinerSystem

lemma steiner_of (n k t m : ℕ) (f : Fin m → Finset (Fin n)) (htk : t ≤ k)
    (hsize : ∀ i, (f i).card = k)
    (hint : ∀ i j, i ≠ j → (f i ∩ f j).card < t)
    (hcount : m * k.choose t = n.choose t) : Nonempty (SteinerSystem n k t) := by
  classical
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have := hint i j hne
    rw [hij, Finset.inter_self, hsize] at this
    omega
  set B := Finset.univ.image f
  have hBint : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → (b₁ ∩ b₂).card < t := by
    intro b₁ h₁ b₂ h₂ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h₂
    exact hint i j (fun h => hne (by rw [h]))
  have hBsize : ∀ b ∈ B, b.card = k := by
    intro b hb; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb; exact hsize i
  have hBcard : B.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨B, fun b hb => hBsize b hb, fun c hc => ?_⟩⟩
  have hdisj : (B : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.powersetCard t) := by
    intro b₁ h₁ b₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_powersetCard] at hd₁ hd₂
    have := Finset.card_le_card (Finset.subset_inter hd₁.1 hd₂.1)
    have := hBint b₁ h₁ b₂ h₂ hne
    omega
  have hU : B.biUnion (fun b => b.powersetCard t) = (Finset.univ : Finset (Fin n)).powersetCard t := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨b, -, hd⟩ := Finset.mem_biUnion.mp hd
      rw [Finset.mem_powersetCard] at hd ⊢
      exact ⟨Finset.subset_univ _, hd.2⟩
    · rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Finset.sum_congr rfl (fun b hb => by rw [Finset.card_powersetCard, hBsize b hb]),
        Finset.sum_const, smul_eq_mul, hBcard, hcount]
  have hc' : c ∈ B.biUnion (fun b => b.powersetCard t) := by
    rw [hU, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hc⟩
  obtain ⟨b, hb, hcb⟩ := Finset.mem_biUnion.mp hc'
  rw [Finset.mem_powersetCard] at hcb
  refine ⟨b, ⟨hb, hcb.1⟩, fun b' ⟨hb', hcb'⟩ => ?_⟩
  by_contra hne
  have := Finset.card_le_card (Finset.subset_inter hcb' hcb.1)
  have := hBint b' hb' b hb hne
  omega

def fam : Fin 30 → Finset (Fin 10) := ![{0, 1, 2, 8}, {0, 1, 3, 6}, {0, 1, 4, 7}, {0, 1, 5, 9}, {0, 2, 3, 7}, {0, 2, 4, 5}, {0, 2, 6, 9}, {0, 3, 5, 8}, {0, 3, 4, 9}, {0, 4, 6, 8}, {0, 5, 6, 7}, {0, 7, 8, 9}, {1, 2, 3, 9}, {1, 2, 4, 6}, {1, 2, 5, 7}, {1, 3, 4, 5}, {1, 3, 7, 8}, {1, 4, 8, 9}, {1, 5, 6, 8}, {1, 6, 7, 9}, {2, 3, 4, 8}, {2, 3, 5, 6}, {2, 4, 7, 9}, {2, 5, 8, 9}, {2, 6, 7, 8}, {3, 4, 6, 7}, {3, 5, 7, 9}, {3, 6, 8, 9}, {4, 5, 6, 9}, {4, 5, 7, 8}]

theorem solution : Nonempty (SteinerSystem 10 4 3) :=
  steiner_of 10 4 3 30 fam (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
