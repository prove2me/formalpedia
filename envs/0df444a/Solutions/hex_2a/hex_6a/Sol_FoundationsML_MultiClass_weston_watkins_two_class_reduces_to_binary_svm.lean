-- Prove2me | solution 1 for FoundationsML.MultiClass.weston_watkins_two_class_reduces_to_binary_svm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:35:15.008796+00:00
-- url     : https://prove2.me/submissions/f8ae1f0b-dd1f-43be-8adf-fbca8e5f167f

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : ℕ}
    (x : Fin l → E) (y : Fin l → Fin 2) (C : ℝ) :
    -- (a) every feasible point of the k = 2 Weston–Watkins problem yields a feasible binary SVM
    --     point with at most half the objective
    (∀ (w : Fin 2 → E) (b : Fin 2 → ℝ) (ξ : Fin l → Fin 2 → ℝ),
      (∀ i m, m ≠ y i → 0 ≤ ξ i m) →
      (∀ i m, m ≠ y i → inner ℝ (w m) (x i) + b m + 2 - ξ i m ≤ inner ℝ (w (y i)) (x i) + b (y i)) →
      ∃ (v : E) (β : ℝ) (ζ : Fin l → ℝ),
        (∀ i, 0 ≤ ζ i) ∧
        (∀ i, 1 - ζ i ≤ (if y i = 0 then (1 : ℝ) else -1) * (inner ℝ v (x i) + β)) ∧
        2 * (1 / 2 * ‖v‖ ^ 2 + C * ∑ i, ζ i) ≤
          1 / 2 * ∑ m, ‖w m‖ ^ 2 + C * ∑ i, ∑ m, (if m = y i then 0 else ξ i m)) ∧
    -- (b) every feasible binary SVM point yields a feasible Weston–Watkins point
    --     (w₁ = -w₂, b₁ = -b₂, ξ = 2ζ) with exactly twice the objective
    (∀ (v : E) (β : ℝ) (ζ : Fin l → ℝ), (∀ i, 0 ≤ ζ i) →
      (∀ i, 1 - ζ i ≤ (if y i = 0 then (1 : ℝ) else -1) * (inner ℝ v (x i) + β)) →
      let w : Fin 2 → E := ![v, -v]
      let b : Fin 2 → ℝ := ![β, -β]
      let ξ : Fin l → Fin 2 → ℝ := fun i _ => 2 * ζ i
      (∀ i m, m ≠ y i → 0 ≤ ξ i m) ∧
      (∀ i m, m ≠ y i → inner ℝ (w m) (x i) + b m + 2 - ξ i m ≤ inner ℝ (w (y i)) (x i) + b (y i)) ∧
      1 / 2 * ∑ m, ‖w m‖ ^ 2 + C * ∑ i, ∑ m, (if m = y i then 0 else ξ i m) =
        2 * (1 / 2 * ‖v‖ ^ 2 + C * ∑ i, ζ i) ∧
      -- and the decision rule (4) prefers class 0 exactly when the binary SVM score is positive
      (∀ z : E, inner ℝ (w 1) z + b 1 < inner ℝ (w 0) z + b 0 ↔ 0 < inner ℝ v z + β)) := by
  refine ⟨fun w b ξ hξ hc => ?_, fun v β ζ hζ hc => ?_⟩
  · -- the other label
    set o : Fin l → Fin 2 := fun i => if y i = 0 then 1 else 0 with ho
    have hoy : ∀ i, o i ≠ y i := by
      intro i; simp only [ho]; split_ifs with h
      · rw [h]; decide
      · intro h'; exact h h'.symm
    have hsum : ∀ i, ∑ m, (if m = y i then 0 else ξ i m) = ξ i (o i) := by
      intro i
      rw [Fin.sum_univ_two]
      rcases Fin.exists_fin_two.1 ⟨y i, rfl⟩ with h | h <;> simp [ho, h]
    refine ⟨(1 / 2 : ℝ) • (w 0 - w 1), (b 0 - b 1) / 2, fun i => ξ i (o i) / 2,
      fun i => div_nonneg (hξ i (o i) (hoy i)) (by norm_num), fun i => ?_, ?_⟩
    · have h := hc i (o i) (hoy i)
      rw [inner_smul_left, inner_sub_left]
      simp only [ho] at h ⊢
      rcases Fin.exists_fin_two.1 ⟨y i, rfl⟩ with hy | hy <;> simp [hy] at h ⊢ <;> linarith
    · rw [Fin.sum_univ_two]
      simp_rw [hsum]
      have hp : ‖(1 / 2 : ℝ) • (w 0 - w 1)‖ ^ 2 ≤ (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) / 2 := by
        rw [norm_smul, mul_pow]
        have h1 := norm_sub_le (w 0) (w 1)
        have h2 : ‖w 0 - w 1‖ ^ 2 ≤ (‖w 0‖ + ‖w 1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        norm_num
        nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖)]
      have hs : ∑ i, ξ i (o i) / 2 = (∑ i, ξ i (o i)) / 2 := by rw [Finset.sum_div]
      rw [hs]
      nlinarith
  · intro w b ξ
    have hsum : ∀ i, ∑ m, (if m = y i then 0 else ξ i m) = 2 * ζ i := by
      intro i
      rw [Fin.sum_univ_two]
      rcases Fin.exists_fin_two.1 ⟨y i, rfl⟩ with h | h <;> simp [ξ, h]
    refine ⟨fun i m _ => by simp only [ξ]; linarith [hζ i], fun i m hm => ?_, ?_, fun z => ?_⟩
    · have h := hc i
      rcases Fin.exists_fin_two.1 ⟨y i, rfl⟩ with hy | hy <;>
        rcases Fin.exists_fin_two.1 ⟨m, rfl⟩ with hm' | hm'
      · exact absurd (hm'.trans hy.symm) hm
      · simp only [w, b, ξ, hy, hm', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          inner_neg_left] at h ⊢
        simp at h; linarith
      · simp only [w, b, ξ, hy, hm', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          inner_neg_left] at h ⊢
        simp at h; linarith
      · exact absurd (hm'.trans hy.symm) hm
    · simp_rw [hsum]
      simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        norm_neg]
      rw [← Finset.mul_sum]
      ring
    · simp only [w, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, inner_neg_left]
      constructor <;> intro h <;> linarith
