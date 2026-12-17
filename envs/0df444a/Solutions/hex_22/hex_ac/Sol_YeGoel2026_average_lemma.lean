-- Prove2me | solution 1 for YeGoel2026.average_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:13:29.88819+00:00
-- url     : https://prove2.me/submissions/49fd1328-ee03-46e2-a377-74ecfb50c179

import Mathlib
import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace YeGoel2026

theorem cut_succ_sub {n : ℕ} (x μ : Fin n → ℝ) (j : Fin n) :
    cutTension x μ ((j : ℕ) + 1) - cutTension x μ j =
      (∑ b : Fin n, if j < b ∧ |x j - x b| ≤ 1 then μ j * μ b * |x j - x b| else 0)
      - (∑ a : Fin n, if a < j ∧ |x a - x j| ≤ 1 then μ a * μ j * |x a - x j| else 0) := by
  unfold cutTension
  rw [← Finset.sum_sub_distrib]
  have hpair : ∀ a b : Fin n,
      ((if (a : ℕ) < j + 1 ∧ (j : ℕ) + 1 ≤ b ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0)
        - (if (a : ℕ) < j ∧ (j : ℕ) ≤ b ∧ |x a - x b| ≤ 1 then μ a * μ b * |x a - x b| else 0))
      = (if a = j then (if j < b ∧ |x j - x b| ≤ 1 then μ j * μ b * |x j - x b| else 0) else 0)
        - (if b = j then (if a < j ∧ |x a - x j| ≤ 1 then μ a * μ j * |x a - x j| else 0) else 0) := by
    intro a b
    by_cases hab : a = j
    · subst hab
      by_cases hb : b = a
      · subst hb; simp
      · have : a < b ∨ b < a := lt_or_gt_of_ne (Ne.symm hb)
        rcases this with h | h
        · have h' : (a : ℕ) < b := h
          simp [hb, h, show (a : ℕ) + 1 ≤ b by omega]
        · have h' : (b : ℕ) < a := h
          simp [hb, show ¬ (a : ℕ) + 1 ≤ b by omega, show ¬ (a : ℕ) ≤ b by omega, not_lt.mpr h.le]
    · by_cases hb : b = j
      · subst hb
        have : a < b ∨ b < a := lt_or_gt_of_ne hab
        rcases this with h | h
        · have h' : (a : ℕ) < b := h
          simp [hab, h, show ¬ (b : ℕ) + 1 ≤ b by omega]
        · have h' : (b : ℕ) < a := h
          simp [hab, show ¬ (a : ℕ) < b + 1 by omega, show ¬ (a : ℕ) < b by omega, not_lt.mpr h.le]
      · have ha' : (a : ℕ) ≠ j := fun h => hab (Fin.ext h)
        have hb' : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
        simp only [hab, hb, if_false, sub_zero]
        have e1 : ((a : ℕ) < j + 1 ∧ (j : ℕ) + 1 ≤ b) ↔ ((a : ℕ) < j ∧ (j : ℕ) ≤ b) := by omega
        by_cases hc : (a : ℕ) < j ∧ (j : ℕ) ≤ b
        · have hc' := e1.mpr hc
          by_cases hs : |x a - x b| ≤ 1
          · simp [hc, hc', hs]
          · simp [hs]
        · have hc' : ¬ ((a : ℕ) < j + 1 ∧ (j : ℕ) + 1 ≤ b) := fun h => hc (e1.mp h)
          rw [if_neg (fun h => hc' ⟨h.1, h.2.1⟩), if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
          simp
  simp_rw [← Finset.sum_sub_distrib, hpair, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  · rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem seenMass_pos {n : ℕ} (x μ : Fin n → ℝ) (hμ : ∀ k, 0 < μ k) (j : Fin n) :
    0 < seenMass x μ j := by
  unfold seenMass
  apply Finset.sum_pos (fun k _ => hμ k)
  exact ⟨j, by simp [seen]⟩

theorem tension_diff {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (j : Fin n) :
    cutTension x μ ((j : ℕ) + 1) - cutTension x μ j = μ j * seenMass x μ j * (wStep x μ j - x j) := by
  rw [cut_succ_sub]
  have hσ := seenMass_pos x μ hμ j
  have hR : μ j * seenMass x μ j * (wStep x μ j - x j)
      = ∑ k : Fin n, if |x j - x k| ≤ 1 then μ j * μ k * (x k - x j) else 0 := by
    unfold wStep
    rw [mul_sub, mul_assoc, mul_div_cancel₀ _ hσ.ne']
    unfold seenMass seen
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hR, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases lt_trichotomy j k with h | h | h
  · have hle : x j ≤ x k := hx h.le
    have hnk : ¬ k < j := not_lt.mpr h.le
    rw [abs_of_nonpos (by linarith : x j - x k ≤ 0)]
    by_cases hs : |x j - x k| ≤ 1
    · rw [abs_of_nonpos (by linarith : x j - x k ≤ 0)] at hs
      simp [h, hnk]
    · rw [abs_of_nonpos (by linarith : x j - x k ≤ 0)] at hs
      simp [h, hnk]
  · subst h; simp
  · have hle : x k ≤ x j := hx h.le
    have hnk : ¬ j < k := not_lt.mpr h.le
    rw [abs_of_nonpos (by linarith : x k - x j ≤ 0)]
    have e : |x j - x k| = x j - x k := abs_of_nonneg (by linarith)
    rw [e]
    by_cases hs : x j - x k ≤ 1
    · simp only [hs, hnk, h, true_and, false_and, if_true, if_false]
      have : -(x k - x j) ≤ 1 := by linarith
      simp only [this, if_true]
      ring
    · have : ¬ -(x k - x j) ≤ 1 := by intro h'; apply hs; linarith
      simp [hs]


theorem cutTension_nonneg {n : ℕ} (x μ : Fin n → ℝ) (hμ : ∀ k, 0 < μ k) (m : ℕ) :
    0 ≤ cutTension x μ m := by
  unfold cutTension
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  split_ifs
  · exact mul_nonneg (mul_nonneg (hμ a).le (hμ b).le) (abs_nonneg _)
  · exact le_rfl

theorem cut_eq_sum_pairs {n : ℕ} (x μ : Fin n → ℝ) (m : ℕ) (S : Finset (Fin n × Fin n))
    (hS : ∀ a b : Fin n, (a : ℕ) < m → m ≤ (b : ℕ) → |x a - x b| ≤ 1 → (a, b) ∈ S) :
    cutTension x μ m = ∑ p ∈ S, (if (p.1 : ℕ) < m ∧ m ≤ (p.2 : ℕ) ∧ |x p.1 - x p.2| ≤ 1
      then μ p.1 * μ p.2 * |x p.1 - x p.2| else 0) := by
  unfold cutTension
  rw [← Finset.sum_product' (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin n)))
    (f := fun a b => if (a : ℕ) < m ∧ m ≤ (b : ℕ) ∧ |x a - x b| ≤ 1
      then μ a * μ b * |x a - x b| else 0)]
  symm
  apply Finset.sum_subset (by intro p _; simp)
  intro p _ hp
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  exact hp (hS p.1 p.2 h1 h2 h3)

theorem seenMass_ge_pair {n : ℕ} (x μ : Fin n → ℝ) (hμ : ∀ k, 0 < μ k) (i j : Fin n)
    (hij : i ≠ j) (hs : |x i - x j| ≤ 1) : μ i + μ j ≤ seenMass x μ i := by
  unfold seenMass
  have hsub : ({i, j} : Finset (Fin n)) ⊆ seen x i := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [seen, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl
    · simp
    · exact hs
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (hμ k).le) (f := μ)
  rwa [Finset.sum_pair hij] at this

theorem average_lemma_arch {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (i i₁ : Fin n) (hi : (i₁ : ℕ) = i + 1)
    (hcut : ∀ a b : Fin n, (a : ℕ) < i + 1 → (i : ℕ) + 1 ≤ b → |x a - x b| ≤ 1 → a = i ∧ b = i₁)
    (hcut' : ∀ a b : Fin n, (a : ℕ) < i + 1 → (i : ℕ) + 1 ≤ b →
      |wStep x μ a - wStep x μ b| ≤ 1 → a = i ∧ b = i₁)
    (hsee : |x i - x i₁| ≤ 1) (hsee' : |wStep x μ i - wStep x μ i₁| ≤ 1) :
    cutTension (wStep x μ) μ ((i : ℕ) + 1) =
        μ i₁ / seenMass x μ i * cutTension x μ i
        + (1 - μ i₁ / seenMass x μ i - μ i / seenMass x μ i₁) * cutTension x μ ((i : ℕ) + 1)
        + μ i / seenMass x μ i₁ * cutTension x μ ((i : ℕ) + 2) ∧
      0 ≤ μ i₁ / seenMass x μ i ∧ 0 ≤ μ i / seenMass x μ i₁ ∧
      μ i₁ / seenMass x μ i + μ i / seenMass x μ i₁ ≤ 1 := by
  set x' := wStep x μ with hx'
  set σi := seenMass x μ i
  set σj := seenMass x μ i₁
  set F0 := cutTension x μ i
  set F1 := cutTension x μ ((i : ℕ) + 1)
  set F2 := cutTension x μ ((i : ℕ) + 2)
  have hne : i ≠ i₁ := fun h => by rw [h] at hi; omega
  have hσi : μ i + μ i₁ ≤ σi := seenMass_ge_pair x μ hμ i i₁ hne hsee
  have hσj : μ i₁ + μ i ≤ σj :=
    seenMass_ge_pair x μ hμ i₁ i (Ne.symm hne) (by rw [abs_sub_comm]; exact hsee)
  have hμi := hμ i
  have hμj := hμ i₁
  have hσi0 : 0 < σi := by linarith
  have hσj0 : 0 < σj := by linarith
  have hα : 0 ≤ μ i₁ / σi := div_nonneg hμj.le hσi0.le
  have hβ : 0 ≤ μ i / σj := div_nonneg hμi.le hσj0.le
  have hαβ : μ i₁ / σi + μ i / σj ≤ 1 := by
    have h1 : μ i₁ / σi ≤ μ i₁ / (μ i + μ i₁) :=
      div_le_div_of_nonneg_left hμj.le (by linarith) hσi
    have h2 : μ i / σj ≤ μ i / (μ i + μ i₁) :=
      div_le_div_of_nonneg_left hμi.le (by linarith) (by linarith)
    have h3 : μ i₁ / (μ i + μ i₁) + μ i / (μ i + μ i₁) = 1 := by
      field_simp; ring
    linarith
  -- tensions on the cut, before and after
  have hle : x i ≤ x i₁ := hx (by rw [Fin.le_def]; omega)
  have hF1 : F1 = μ i * μ i₁ * (x i₁ - x i) := by
    simp only [F1]
    rw [cut_eq_sum_pairs x μ _ {(i, i₁)} (fun a b ha hb hs => by
      obtain ⟨r1, r2⟩ := hcut a b ha hb hs; simp [r1, r2])]
    rw [Finset.sum_singleton, if_pos ⟨by simp, by simp [hi], hsee⟩,
      abs_of_nonpos (by linarith : x i - x i₁ ≤ 0)]
    ring
  have hF' : cutTension x' μ ((i : ℕ) + 1) = μ i * μ i₁ * |x' i - x' i₁| := by
    rw [cut_eq_sum_pairs x' μ _ {(i, i₁)} (fun a b ha hb hs => by
      obtain ⟨r1, r2⟩ := hcut' a b ha hb hs; simp [r1, r2])]
    rw [Finset.sum_singleton, if_pos ⟨by simp, by simp [hi], hsee'⟩]
  have hd0 := tension_diff x μ hx hμ i
  have hd1 := tension_diff x μ hx hμ i₁
  rw [hi, show (i : ℕ) + 1 + 1 = (i : ℕ) + 2 by omega] at hd1
  change F1 - F0 = μ i * σi * (x' i - x i) at hd0
  change F2 - F1 = μ i₁ * σj * (x' i₁ - x i₁) at hd1
  have hsigned : μ i * μ i₁ * (x' i₁ - x' i) =
      μ i₁ / σi * F0 + (1 - μ i₁ / σi - μ i / σj) * F1 + μ i / σj * F2 := by
    have eA : μ i₁ / σi * (F0 - F1) = -(μ i₁ * μ i * (x' i - x i)) := by
      rw [show F0 - F1 = -(μ i * σi * (x' i - x i)) by linarith]
      field_simp
    have eB : μ i / σj * (F2 - F1) = μ i * μ i₁ * (x' i₁ - x i₁) := by
      rw [hd1]; field_simp
    have : μ i₁ / σi * F0 + (1 - μ i₁ / σi - μ i / σj) * F1 + μ i / σj * F2
        = F1 + μ i₁ / σi * (F0 - F1) + μ i / σj * (F2 - F1) := by ring
    rw [this, eA, eB, hF1]
    ring
  have hF0n : 0 ≤ F0 := cutTension_nonneg x μ hμ _
  have hF1n : 0 ≤ F1 := cutTension_nonneg x μ hμ _
  have hF2n : 0 ≤ F2 := cutTension_nonneg x μ hμ _
  have hnn : 0 ≤ μ i₁ / σi * F0 + (1 - μ i₁ / σi - μ i / σj) * F1 + μ i / σj * F2 := by
    have := mul_nonneg hα hF0n
    have := mul_nonneg (by linarith : 0 ≤ 1 - μ i₁ / σi - μ i / σj) hF1n
    have := mul_nonneg hβ hF2n
    linarith
  have hord : x' i ≤ x' i₁ := by
    have hp : 0 < μ i * μ i₁ := mul_pos hμi hμj
    by_contra hc; push Not at hc
    have : μ i * μ i₁ * (x' i₁ - x' i) < 0 := mul_neg_of_pos_of_neg hp (by linarith)
    linarith
  refine ⟨?_, hα, hβ, hαβ⟩
  rw [hF', abs_of_nonpos (by linarith : x' i - x' i₁ ≤ 0), ← hsigned]
  ring

end YeGoel2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open YeGoel2026 in
theorem solution {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (i i₁ : Fin n) (hi : (i₁ : ℕ) = i + 1)
    (hcut : ∀ a b : Fin n, (a : ℕ) < i + 1 → (i : ℕ) + 1 ≤ b → |x a - x b| ≤ 1 → a = i ∧ b = i₁)
    (hcut' : ∀ a b : Fin n, (a : ℕ) < i + 1 → (i : ℕ) + 1 ≤ b →
      |wStep x μ a - wStep x μ b| ≤ 1 → a = i ∧ b = i₁)
    (hsee : |x i - x i₁| ≤ 1) (hsee' : |wStep x μ i - wStep x μ i₁| ≤ 1) :
    cutTension (wStep x μ) μ ((i : ℕ) + 1) =
        μ i₁ / seenMass x μ i * cutTension x μ i
        + (1 - μ i₁ / seenMass x μ i - μ i / seenMass x μ i₁) * cutTension x μ ((i : ℕ) + 1)
        + μ i / seenMass x μ i₁ * cutTension x μ ((i : ℕ) + 2) ∧
      0 ≤ μ i₁ / seenMass x μ i ∧ 0 ≤ μ i / seenMass x μ i₁ ∧
      μ i₁ / seenMass x μ i + μ i / seenMass x μ i₁ ≤ 1 := by
  apply YeGoel2026.average_lemma_arch <;> assumption
