-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_form_constant_optimal_without_dominant_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:58:21.031136+00:00
-- url     : https://prove2.me/submissions/1696da9f-6cc3-45dc-aea5-fc2947fa82ec

import Mathlib

open Finset

theorem solution {K : ℕ} (hK : 2 ≤ K) (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ)
    (hanti : Antitone φ) (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1)
    (hhalf : ∀ c, q c ≤ 1 / 2) :
    let M : (Fin K → ℝ) → Fin K → ℝ := fun f c =>
      (univ.erase c).sup' ((erase_nonempty (mem_univ c)).2
        (univ_nontrivial_iff.2 (Fin.nontrivial_iff_two_le.2 hK))) f
    let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, q c * φ (f c - M f c)
    (∀ f, φ 0 ≤ W f) ∧ W 0 = φ 0 ∧
    (∀ c : Fin K, ∃ f : Fin K → ℝ, (∀ k, f k ≤ f c) ∧ ∀ g, W f ≤ W g) := by
  intro M W
  have hW0 : W 0 = φ 0 := by
    simp only [W, M, Pi.zero_apply, sup'_const, sub_zero]
    rw [← sum_mul, hq1, one_mul]
  have hlow : ∀ f, φ 0 ≤ W f := by
    intro f
    obtain ⟨t, -, ht⟩ := exists_max_image univ f ⟨⟨0, by omega⟩, mem_univ _⟩
    set s := M f t
    -- s = f k for some k ≠ t, hence s ≤ f t
    have hs_le : s ≤ f t := by
      simp only [s, M]
      exact sup'_le _ _ fun k _ => ht k (mem_univ k)
    set δ := f t - s
    have hδ : 0 ≤ δ := by simp only [δ]; linarith
    have hother : ∀ c, c ≠ t → φ (-δ) ≤ φ (f c - M f c) := by
      intro c hct
      have h1 : f t ≤ M f c := by
        simp only [M]; exact le_sup' f (mem_erase.2 ⟨Ne.symm hct, mem_univ t⟩)
      have h2 : f c ≤ s := by
        simp only [s, M]; exact le_sup' f (mem_erase.2 ⟨hct, mem_univ c⟩)
      apply hanti
      simp only [δ]; linarith
    have hsplit : W f = q t * φ (f t - M f t) + ∑ c ∈ univ.erase t, q c * φ (f c - M f c) :=
      (add_sum_erase _ _ (mem_univ t)).symm
    have hrest : (1 - q t) * φ (-δ) ≤ ∑ c ∈ univ.erase t, q c * φ (f c - M f c) := by
      have hq' : ∑ c ∈ univ.erase t, q c = 1 - q t := by
        have := add_sum_erase univ q (mem_univ t); linarith
      rw [← hq', sum_mul]
      exact sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hother c (ne_of_mem_erase hc)) (hq0 c)
    have hmid : φ 0 ≤ (1 / 2) * φ δ + (1 / 2) * φ (-δ) := by
      have := hconv.2 (Set.mem_univ δ) (Set.mem_univ (-δ)) (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have e : (1 / 2 : ℝ) * δ + 1 / 2 * -δ = 0 := by ring
      rw [e] at this; exact this
    have hmono : φ δ ≤ φ (-δ) := hanti (by linarith)
    have hmain : (1 / 2) * φ δ + (1 / 2) * φ (-δ) ≤ q t * φ δ + (1 - q t) * φ (-δ) := by
      nlinarith [mul_nonneg (by linarith [hhalf t] : (0:ℝ) ≤ 1 / 2 - q t) (sub_nonneg.2 hmono)]
    rw [hsplit]
    have : f t - M f t = δ := rfl
    rw [this]
    linarith
  exact ⟨hlow, hW0, fun c => ⟨0, fun k => le_refl _, fun g => hW0 ▸ hlow g⟩⟩
