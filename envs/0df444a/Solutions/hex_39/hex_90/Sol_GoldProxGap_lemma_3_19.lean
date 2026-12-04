-- Prove2me | solution 1 for GoldProxGap.lemma_3_19
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:45:40.772597+00:00
-- url     : https://prove2.me/submissions/956ffee4-7a46-407d-8221-1ddafb310171

import Mathlib

open scoped Classical

namespace GoldProxGapAux

lemma card_eq_pairs {α : Type*} (M : ℕ) (f : Fin M → α) :
    (Finset.univ.filter (fun ij : Fin M × Fin M => f ij.1 = f ij.2)).card =
      M + 2 * (Finset.univ.filter
        (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ f ij.1 = f ij.2)).card := by
  set E := Finset.univ.filter (fun ij : Fin M × Fin M => f ij.1 = f ij.2)
  have h1 := Finset.card_filter_add_card_filter_not
    (s := E) (fun ij : Fin M × Fin M => ij.1 < ij.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := E.filter (fun ij : Fin M × Fin M => ¬ ij.1 < ij.2))
    (fun ij : Fin M × Fin M => ij.1 = ij.2)
  have hlt : E.filter (fun ij : Fin M × Fin M => ij.1 < ij.2) =
      Finset.univ.filter (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ f ij.1 = f ij.2) := by
    ext ij; simp [E, and_comm]
  have hdiag : ((E.filter (fun ij : Fin M × Fin M => ¬ ij.1 < ij.2)).filter
      (fun ij : Fin M × Fin M => ij.1 = ij.2)).card = M := by
    have : ((E.filter (fun ij : Fin M × Fin M => ¬ ij.1 < ij.2)).filter
        (fun ij : Fin M × Fin M => ij.1 = ij.2)) = Finset.univ.image (fun i : Fin M => (i, i)) := by
      ext ⟨i, j⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, rfl⟩; exact ⟨i, rfl, rfl⟩
      · rintro ⟨k, rfl, rfl⟩; exact ⟨⟨rfl, lt_irrefl _⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  have hgt : ((E.filter (fun ij : Fin M × Fin M => ¬ ij.1 < ij.2)).filter
      (fun ij : Fin M × Fin M => ¬ ij.1 = ij.2)).card =
      (Finset.univ.filter (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ f ij.1 = f ij.2)).card := by
    apply Finset.card_bij (fun ij _ => (ij.2, ij.1))
    · rintro ⟨i, j⟩ h
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact ⟨lt_of_le_of_ne (not_lt.mp h.1.2) (Ne.symm h.2), h.1.1.symm⟩
    · rintro ⟨i, j⟩ _ ⟨k, l⟩ _ h
      simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      refine ⟨(j, i), ?_, rfl⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨h.2.symm, not_lt.mpr h.1.le⟩, h.1.ne'⟩
  rw [← h1, ← h2, hlt, hdiag, hgt]
  ring

lemma card_eq_sum_sq {α : Type*} (M : ℕ) (f : Fin M → α) :
    (Finset.univ.filter (fun ij : Fin M × Fin M => f ij.1 = f ij.2)).card =
      ∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun i => f i = y)).card ^ 2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ij : Fin M × Fin M => f ij.1)
    (t := Finset.univ.image f) (by intro x _; simp)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨rfl, h.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩

lemma key {α : Type*} (M : ℕ) (f : Fin M → α) :
    M ≤ (Finset.univ.image f).card + (Finset.univ.filter
        (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ f ij.1 = f ij.2)).card ∧
    M ^ 2 ≤ (Finset.univ.image f).card * (M + 2 * (Finset.univ.filter
        (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ f ij.1 = f ij.2)).card) := by
  set c := (Finset.univ.filter
        (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ f ij.1 = f ij.2)).card
  set S := Finset.univ.image f
  set s : α → ℕ := fun y => (Finset.univ.filter (fun i => f i = y)).card
  have hsq : ∑ y ∈ S, s y ^ 2 = M + 2 * c := by
    rw [← card_eq_sum_sq, card_eq_pairs]
  have hsum : ∑ y ∈ S, s y = M := by
    have := Finset.card_eq_sum_card_image f (Finset.univ : Finset (Fin M))
    simpa [s, S] using this.symm
  have hpos : ∀ y ∈ S, 1 ≤ s y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨i, by simp⟩
  refine ⟨?_, ?_⟩
  · have hle : ∑ y ∈ S, 3 * s y ≤ ∑ y ∈ S, (s y ^ 2 + 2) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      have := hpos y hy; rcases Nat.lt_or_ge (s y) 2 with h | h <;> nlinarith
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsq, hsum] at hle
    simp at hle
    have := hsum; omega
  · have := sq_sum_le_card_mul_sum_sq (s := S) (f := s)
    rw [hsum, hsq] at this
    exact this

end GoldProxGapAux

theorem solution {P : Type*} [Fintype P] {α : Type*} [Zero α] (M : ℕ) (hM : 1 ≤ M)
    (hr : 0 < Fintype.card P) (v : P → Fin M → α) (F : ℝ)
    (hF : (∑ p : P, ((Finset.univ.filter
      (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ v p ij.1 = v p ij.2)).card : ℝ)) ≤ F) :
    ∃ p : P,
      (M : ℝ) - (⌊F / (Fintype.card P : ℝ)⌋ : ℝ) ≤ ((Finset.univ.image (v p)).card : ℝ) ∧
      ⌈((Fintype.card P : ℝ) * (M : ℝ) ^ 2) / ((Fintype.card P : ℝ) * M + 2 * F)⌉ ≤
        ((Finset.univ.image (v p)).card : ℤ) ∧
      ((Finset.univ.image (v p)).filter (fun y => y = 0)).card ≤ 1 := by
  set c : P → ℕ := fun p => (Finset.univ.filter
      (fun ij : Fin M × Fin M => ij.1 < ij.2 ∧ v p ij.1 = v p ij.2)).card
  have hne : (Finset.univ : Finset P).Nonempty := Finset.univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp hr)
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ c hne
  set r : ℝ := (Fintype.card P : ℝ)
  have hr' : (0 : ℝ) < r := by simp [r, hr]
  have hrc : r * (c p : ℝ) ≤ F := by
    calc r * (c p : ℝ) = ∑ _q : P, (c p : ℝ) := by simp [r]
      _ ≤ ∑ q : P, (c q : ℝ) := Finset.sum_le_sum (fun q _ => by exact_mod_cast hp q (by simp))
      _ ≤ F := hF
  have hcF : (c p : ℝ) ≤ F / r := by rw [le_div_iff₀ hr']; linarith
  have hfl : ((c p : ℤ)) ≤ ⌊F / r⌋ := Int.le_floor.mpr (by exact_mod_cast hcF)
  have hfl' : ((c p : ℝ)) ≤ (⌊F / r⌋ : ℝ) := by exact_mod_cast hfl
  obtain ⟨k1, k2⟩ := GoldProxGapAux.key M (v p)
  set D := (Finset.univ.image (v p)).card
  have k1' : (M : ℝ) ≤ D + c p := by exact_mod_cast k1
  have k2' : (M : ℝ) ^ 2 ≤ D * (M + 2 * c p) := by exact_mod_cast k2
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc0 : (0 : ℝ) ≤ c p := by positivity
  refine ⟨p, by linarith, ?_, ?_⟩
  · rw [Int.ceil_le]
    have hden : 0 < r * M + 2 * F := by nlinarith
    rw [div_le_iff₀ hden]
    push_cast
    have hD : (0 : ℝ) ≤ D := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrc hD]
  · rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    rw [ha.2, hb.2]
