-- Prove2me | solution 1 for RecoveryStorage3SUM.Param.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:48.886981+00:00
-- url     : https://prove2.me/submissions/8b58d02f-6b2c-404c-adad-6b0deaefbe35

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
import Theorems.hex_59.hex_d5.Thm_RecoveryStorage3SUM_Param_clean_prob
import Theorems.hex_50.hex_7d.Thm_RecoveryStorage3SUM_Adaptive_binom_tail

set_option autoImplicit false

namespace RS3_PB_lemma_4_4
open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
open Classical

lemma unifProb_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ unifProb S E := by
  unfold unifProb; positivity

lemma unifProb_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    unifProb S E ≤ unifProb S F := by
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩)

lemma unifProb_union {α ι : Type*} (S : Finset α) (T : Finset ι) (E : ι → α → Prop) :
    unifProb S (fun x => ∃ i ∈ T, E i x) ≤ ∑ i ∈ T, unifProb S (E i) := by
  unfold unifProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := T.biUnion (fun i => S.filter (E i))) ?_)) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨hxS, i, hi, he⟩ := hx
    exact ⟨i, hi, hxS, he⟩
  · exact_mod_cast Finset.card_biUnion_le


lemma passing_transfer (A B R : Finset ℤ) (Rp θ K L : ℕ) (E : ℕ → Prop)
    (hrate : ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ)) :
    unifProb (passingAttemptsP A B R Rp θ K L) (fun x => E x.1) ≤
      2 * unifProb (primeSpaceP Rp) E := by
  classical
  have hq0 : 0 ≤ unifProb (primeSpaceP Rp) E := by unfold unifProb; positivity
  rcases (passingAttemptsP A B R Rp θ K L).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    have h0 : unifProb (∅ : Finset (ℕ × (Fin K → A → Fin L))) (fun x => E x.1) = 0 := by
      simp [unifProb]
    rw [h0]; linarith
  unfold unifProb
  have hP : (0 : ℝ) < (passingAttemptsP A B R Rp θ K L).card := by exact_mod_cast hne.card_pos
  have hsub : (passingAttemptsP A B R Rp θ K L).filter (fun x => E x.1) ⊆
      (primeSpaceP Rp).filter E ×ˢ partitionsSpace A K L := by
    intro x hx
    simp only [passingAttemptsP, attemptSpaceP, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.1.1, hx.2⟩, hx.1.1.2⟩
  have hcardA : ((attemptSpaceP A Rp K L).card : ℝ) =
      (primeSpaceP Rp).card * (partitionsSpace A K L).card := by
    unfold attemptSpaceP; rw [Finset.card_product]; push_cast; ring
  have h1 : (((passingAttemptsP A B R Rp θ K L).filter (fun x => E x.1)).card : ℝ) ≤
      ((primeSpaceP Rp).filter E).card * (partitionsSpace A K L).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product] at this
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (primeSpaceP Rp).card with h0 | hpos
  · exfalso
    have : ((attemptSpaceP A Rp K L).card : ℝ) = 0 := by rw [hcardA, h0]; simp
    have h2 : (passingAttemptsP A B R Rp θ K L).card ≤ (attemptSpaceP A Rp K L).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have : ((passingAttemptsP A B R Rp θ K L).card : ℝ) ≤ 0 := by
      calc ((passingAttemptsP A B R Rp θ K L).card : ℝ) ≤ (attemptSpaceP A Rp K L).card := by
            exact_mod_cast h2
        _ = 0 := this
    linarith
  have hPS : (0 : ℝ) < (primeSpaceP Rp).card := by exact_mod_cast hpos
  rw [div_le_iff₀ hP]
  have hQ : (0 : ℝ) ≤ (partitionsSpace A K L).card := Nat.cast_nonneg _
  calc (((passingAttemptsP A B R Rp θ K L).filter (fun x => E x.1)).card : ℝ)
      ≤ ((primeSpaceP Rp).filter E).card * (partitionsSpace A K L).card := h1
    _ = (((primeSpaceP Rp).filter E).card / (primeSpaceP Rp).card) *
          ((primeSpaceP Rp).card * (partitionsSpace A K L).card) := by
        field_simp
    _ ≤ (((primeSpaceP Rp).filter E).card / (primeSpaceP Rp).card) *
          (2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ)) := by
        rw [← hcardA]; gcongr
    _ = 2 * (((primeSpaceP Rp).filter E).card / (primeSpaceP Rp).card) *
          (passingAttemptsP A B R Rp θ K L).card := by ring

theorem main (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (Rp θ J K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ⊆ A → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
      unifProb (acceptedRunsP A B R Rp θ J K L)
        (fun runs => ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
          J ≤ 2 * (Finset.univ.filter fun j : Fin J => CleanFor B R (runs j).1 c).card) ≤
        (2 * H * ((A.card : ℝ) + 2) ^ κ + 1) * 2 ^ J *
          (2 * C * R.card * A.card * Real.log ((A.card : ℝ) + 2) / Rp) ^ ((J + 1) / 2) := by
  obtain ⟨C, hC, hclean⟩ := clean_prob H κ
  refine ⟨C, hC, ?_⟩
  intro A B R Rp θ J K L hB hAb hBb hRA hRp2 hRp5 hrate
  set n := A.card with hndef
  set k := J - J / 2 with hk
  set S := passingAttemptsP A B R Rp θ K L with hS
  set M : ℤ := (H : ℤ) * ((n : ℤ) + 2) ^ κ with hM
  set T : Finset ℤ := Finset.Icc (-M) M with hT
  set β : ℝ := 2 * C * R.card * A.card * Real.log ((A.card : ℝ) + 2) / Rp with hβ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    apply div_nonneg _ (Nat.cast_nonneg _)
    have : 0 ≤ Real.log ((A.card : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  have hev : ∀ runs ∈ acceptedRunsP A B R Rp θ J K L,
      (¬ ∀ c : ℤ, PolyBounded H κ n c →
          J ≤ 2 * (Finset.univ.filter fun j : Fin J => CleanFor B R (runs j).1 c).card) →
      ∃ c ∈ T, k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card := by
    intro runs _ h
    push Not at h
    obtain ⟨c, hc, hlt⟩ := h
    refine ⟨c, ?_, ?_⟩
    · unfold PolyBounded at hc
      rw [hT, Finset.mem_Icc]
      constructor <;> [linarith [neg_abs_le c]; linarith [le_abs_self c]]
    · have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin J))) (fun j => CleanFor B R (runs j).1 c)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      omega
  have hstep1 := unifProb_mono _ _ _ hev
  have hstep2 := unifProb_union (acceptedRunsP A B R Rp θ J K L) T
    (fun c runs => k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card)
  have h2k : J ≤ 2 * k := by omega
  have hterm : ∀ c ∈ T, unifProb (acceptedRunsP A B R Rp θ J K L)
      (fun runs => k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card) ≤
      2 ^ J * β ^ k := by
    intro c hc
    have hcb : PolyBounded H κ n c := by
      unfold PolyBounded
      rw [hT, Finset.mem_Icc] at hc
      exact abs_le.2 ⟨by linarith [hc.1], hc.2⟩
    have hq1 := passing_transfer A B R Rp θ K L (fun p => ¬ CleanFor B R p c) hrate
    have hq2 := hclean A B R c Rp hAb hBb hcb hRA hRp2 hRp5
    rw [hB] at hq2
    set q := unifProb S (fun x => ¬ CleanFor B R x.1 c) with hqdef
    have hq0 : 0 ≤ q := unifProb_nonneg _ _
    have hqβ : q ≤ β := by
      have : 2 * (C * R.card * A.card * Real.log ((A.card : ℝ) + 2) / Rp) = β := by
        rw [hβ]; ring
      linarith
    have hbt := binom_tail S (fun x => ¬ CleanFor B R x.1 c) J k
    have hacc : acceptedRunsP A B R Rp θ J K L =
        Fintype.piFinset fun _ : Fin J => S := rfl
    rw [hacc]
    refine le_trans (le_of_eq ?_) (le_trans hbt ?_)
    · unfold unifProb; congr; funext x; congr 2; ext j; simp only [Finset.mem_filter]
    have hch : (J.choose k : ℝ) ≤ 2 ^ J := by
      exact_mod_cast Nat.choose_le_two_pow J k
    exact mul_le_mul hch (pow_le_pow_left₀ hq0 hqβ k) (pow_nonneg hq0 _) (by positivity)
  have hsum : ∑ c ∈ T, unifProb (acceptedRunsP A B R Rp θ J K L)
      (fun runs => k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card) ≤
      (T.card : ℝ) * (2 ^ J * β ^ k) := by
    have := Finset.sum_le_sum hterm
    simpa using this
  have hTc' : (T.card : ℝ) = 2 * (H : ℝ) * ((n : ℝ) + 2) ^ κ + 1 := by
    have hTc : T.card = (2 * M + 1).toNat := by
      rw [hT, Int.card_Icc]; congr 1; ring
    have hM0 : 0 ≤ M := by positivity
    rw [hTc]
    have : ((2 * M + 1).toNat : ℤ) = 2 * M + 1 := Int.toNat_of_nonneg (by linarith)
    have h' : (((2 * M + 1).toNat : ℕ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
      exact_mod_cast this
    rw [h', hM]; push_cast; ring
  have hkJ : k = (J + 1) / 2 := by omega
  have hfin : (T.card : ℝ) * (2 ^ J * β ^ k) =
      (2 * H * ((A.card : ℝ) + 2) ^ κ + 1) * 2 ^ J * β ^ ((J + 1) / 2) := by
    rw [hTc', ← hkJ]; ring
  exact le_trans hstep1 (le_trans hstep2 (le_trans hsum hfin.le))

end RS3_PB_lemma_4_4

open Classical RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param in
theorem solution (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (Rp θ J K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ⊆ A → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
      unifProb (acceptedRunsP A B R Rp θ J K L)
        (fun runs => ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
          J ≤ 2 * (Finset.univ.filter fun j : Fin J => CleanFor B R (runs j).1 c).card) ≤
        (2 * H * ((A.card : ℝ) + 2) ^ κ + 1) * 2 ^ J *
          (2 * C * R.card * A.card * Real.log ((A.card : ℝ) + 2) / Rp) ^ ((J + 1) / 2) :=
  RS3_PB_lemma_4_4.main H κ
