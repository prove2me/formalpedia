-- Prove2me | solution 1 for FoundationsML.MultiClass.output_code_dual_unique_maximizer_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:40:23.825158+00:00
-- url     : https://prove2.me/submissions/27907db7-4b94-4d8d-ad55-8921ade535dd

import Mathlib

open Finset

theorem solution : ¬ (∀ (m k l : ℕ) (β : ℝ), 0 < β → ∀ (h : Fin m → Fin l → ℝ) (y : Fin m → Fin k),
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let Q : (Fin m → Fin k → ℝ) → ℝ := fun η =>
      -(1 / (2 * β)) * ∑ r, ∑ t, (∑ i, h i t * (δ i r - η i r)) ^ 2 +
        ∑ i, ∑ r, η i r * (1 - δ i r)
    let DF : (Fin m → Fin k → ℝ) → Prop := fun η => (∀ i r, 0 ≤ η i r) ∧ ∀ i, ∑ r, η i r = 1
    ∀ η η', DF η → DF η' → (∀ ζ, DF ζ → Q ζ ≤ Q η) → (∀ ζ, DF ζ → Q ζ ≤ Q η') → η = η') := by
  intro H
  have := H 1 3 1 1 one_pos (fun _ _ => 0) (fun _ => 0)
    (fun _ r => if r = 1 then 1 else 0) (fun _ r => if r = 2 then 1 else 0)
  simp only [zero_mul, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at this
  -- both point masses on wrong labels attain the maximal value 1
  have hbound : ∀ ζ : Fin 1 → Fin 3 → ℝ, ((∀ i r, 0 ≤ ζ i r) ∧ ∀ i, ∑ r, ζ i r = 1) →
      ∑ i, ∑ r, ζ i r * (1 - (if (0 : Fin 3) = r then 1 else 0)) ≤ 1 := by
    intro ζ ⟨h0, h1⟩
    have e := h1 0
    rw [Fin.sum_univ_three] at e
    simp [Fin.sum_univ_three]
    have := h0 0 0
    linarith
  have hv1 : ∑ i : Fin 1, ∑ r : Fin 3, (fun (_ : Fin 1) (r : Fin 3) => if r = 1 then (1 : ℝ) else 0) i r *
      (1 - (if (0 : Fin 3) = r then 1 else 0)) = 1 := by
    simp [Fin.sum_univ_succ]
  have hv2 : ∑ i : Fin 1, ∑ r : Fin 3, (fun (_ : Fin 1) (r : Fin 3) => if r = 2 then (1 : ℝ) else 0) i r *
      (1 - (if (0 : Fin 3) = r then 1 else 0)) = 1 := by
    simp [Fin.sum_univ_succ]
  have hDF1 : (∀ (i : Fin 1) (r : Fin 3), (0 : ℝ) ≤ (fun (_ : Fin 1) (r : Fin 3) => if r = 1 then (1 : ℝ) else 0) i r) ∧
      ∀ i : Fin 1, ∑ r : Fin 3, (fun (_ : Fin 1) (r : Fin 3) => if r = 1 then (1 : ℝ) else 0) i r = 1 :=
    ⟨fun i r => by simp only; split_ifs <;> norm_num, fun i => by simp [Fin.sum_univ_succ]⟩
  have hDF2 : (∀ (i : Fin 1) (r : Fin 3), (0 : ℝ) ≤ (fun (_ : Fin 1) (r : Fin 3) => if r = 2 then (1 : ℝ) else 0) i r) ∧
      ∀ i : Fin 1, ∑ r : Fin 3, (fun (_ : Fin 1) (r : Fin 3) => if r = 2 then (1 : ℝ) else 0) i r = 1 :=
    ⟨fun i r => by simp only; split_ifs <;> norm_num, fun i => by simp [Fin.sum_univ_succ]⟩
  have heq := this hDF1 hDF2 (fun ζ hζ => (hbound ζ hζ).trans hv1.ge)
    (fun ζ hζ => (hbound ζ hζ).trans hv2.ge)
  have := congrFun (congrFun heq 0) 1
  simp at this
