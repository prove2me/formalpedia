-- Prove2me | solution 1 for LefebvreVariations.emcMax_one
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:09:45.178132+00:00
-- url     : https://prove2.me/submissions/ae1c4af7-0372-41dd-b452-38ee6062e045

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
open FranklKupavskii2022.EMC Finset

/-- transport a subset of `[1, n]` to `Fin n` via `i ↦ i + 1` -/
def tr (n : ℕ) (S : Finset ℕ) : Finset (Fin n) := univ.filter (fun i : Fin n => i.val + 1 ∈ S)

lemma tr_card (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 n) : (tr n S).card = S.card := by
  apply Finset.card_bij (fun i _ => i.val + 1)
  · intro i hi; simpa [tr] using hi
  · intro i _ j _ h; ext; simpa using h
  · intro x hx
    have := Finset.mem_Icc.mp (hS hx)
    exact ⟨⟨x - 1, by omega⟩, by simp [tr]; rw [show x - 1 + 1 = x by omega]; exact hx, by simp; omega⟩

lemma tr_inj (n : ℕ) (A B : Finset ℕ) (hA : A ⊆ Icc 1 n) (hB : B ⊆ Icc 1 n)
    (h : tr n A = tr n B) : A = B := by
  ext x
  constructor
  · intro hx
    have hx' := Finset.mem_Icc.mp (hA hx)
    have : (⟨x - 1, by omega⟩ : Fin n) ∈ tr n A := by simp [tr]; rw [show x - 1 + 1 = x by omega]; exact hx
    rw [h] at this; simp [tr] at this; rwa [show x - 1 + 1 = x by omega] at this
  · intro hx
    have hx' := Finset.mem_Icc.mp (hB hx)
    have : (⟨x - 1, by omega⟩ : Fin n) ∈ tr n B := by simp [tr]; rw [show x - 1 + 1 = x by omega]; exact hx
    rw [← h] at this; simp [tr] at this; rwa [show x - 1 + 1 = x by omega] at this

lemma tr_not_disjoint (n : ℕ) (A B : Finset ℕ) (hA : A ⊆ Icc 1 n) (h : ¬ Disjoint A B) :
    ¬ Disjoint (tr n A) (tr n B) := by
  rw [Finset.not_disjoint_iff] at h ⊢
  obtain ⟨x, hxA, hxB⟩ := h
  have hx' := Finset.mem_Icc.mp (hA hxA)
  refine ⟨⟨x - 1, by omega⟩, ?_, ?_⟩ <;> simp [tr] <;> rw [show x - 1 + 1 = x by omega] <;> assumption

lemma upper (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Icc 1 n).powersetCard k) (hm : matchingNumber F ≤ 1) :
    F.card ≤ (n - 1).choose (k - 1) := by
  have hsub : ∀ S ∈ F, S ⊆ Icc 1 n ∧ S.card = k := fun S hS => Finset.mem_powersetCard.mp (hF hS)
  -- intersecting
  have hint : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B := by
    intro A hA B hB hdis
    by_cases hAB : A = B
    · subst hAB
      have he : A = ∅ := disjoint_self.mp hdis
      have hc := (hsub A hA).2
      rw [he, Finset.card_empty] at hc; omega
    · have : ({A, B} : Finset (Finset ℕ)).card ≤ matchingNumber F := by
        apply Finset.le_sup (f := Finset.card)
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, ?_⟩
        intro X hX Y hY hXY
        simp at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hXY
        · exact hdis
        · exact hdis.symm
        · exact absurd rfl hXY
      rw [Finset.card_pair hAB] at this; omega
  set G := F.image (tr n)
  have hG : G.card = F.card := Finset.card_image_of_injOn
    (fun A hA B hB h => tr_inj n A B (hsub A hA).1 (hsub B hB).1 h)
  have hGint : (G : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
    exact tr_not_disjoint n A B (hsub A hA).1 (hint A hA B hB)
  have hGsz : (G : Set (Finset (Fin n))).Sized k := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
    rw [tr_card n A (hsub A hA).1, (hsub A hA).2]
  rw [← hG]
  exact Finset.erdos_ko_rado hGint hGsz (by omega)

lemma star_card (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (((Icc 1 n).powersetCard k).filter (fun S => 1 ∈ S)).card = n.choose k - (n - 1).choose k := by
  have hnot : ((Icc 1 n).powersetCard k).filter (fun S => ¬ 1 ∈ S) = (Icc 2 n).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hS, hc⟩, h1⟩
      refine ⟨fun x hx => ?_, hc⟩
      have hxI := Finset.mem_Icc.mp (hS hx)
      have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨hS, hc⟩
      refine ⟨⟨fun x hx => ?_, hc⟩, fun h1 => ?_⟩
      · have := Finset.mem_Icc.mp (hS hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp (hS h1); omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Icc 1 n).powersetCard k) (p := fun S => 1 ∈ S)
  rw [hnot, Finset.card_powersetCard, Finset.card_powersetCard, Nat.card_Icc, Nat.card_Icc] at htot
  rw [show n + 1 - 2 = n - 1 by omega, show n + 1 - 1 = n by omega] at htot
  omega

theorem solution (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    emcMax n k 1 = n.choose k - (n - 1).choose k := by
  have hpas : n.choose k - (n - 1).choose k = (n - 1).choose (k - 1) := by
    have := Nat.choose_succ_succ' (n - 1) (k - 1)
    rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at this
    omega
  apply le_antisymm
  · rw [hpas]
    apply Finset.sup_le
    intro F hF
    rw [Finset.mem_filter, Finset.mem_powerset] at hF
    exact upper n k hk hn F hF.1 hF.2
  · rw [← star_card n k hk (by omega)]
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    apply Finset.sup_le
    intro M hM
    rw [Finset.mem_filter, Finset.mem_powerset] at hM
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hd := hM.2 a ha b hb hab
    have h1a := (Finset.mem_filter.mp (hM.1 ha)).2
    have h1b := (Finset.mem_filter.mp (hM.1 hb)).2
    exact Finset.disjoint_left.mp hd h1a h1b
