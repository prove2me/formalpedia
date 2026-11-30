-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.repetition_amplification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:20:35.00637+00:00
-- url     : https://prove2.me/submissions/14b39704-8ef7-494a-9196-33037d47aa76

import Mathlib

open Classical

namespace RA

lemma pmf_sum_one {α : Type} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  have h := μ.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), h, ENNReal.toReal_one]

theorem amp {α : Type} [Fintype α] (μ : PMF α) (good : α → Prop)
    (hμ : 1 / 2 < ∑ a, (μ a).toReal * (if good a then 1 else 0)) (R : ℕ) :
    ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) ≤
      (1 / 2) ^ R := by
  have h1 : ∀ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) =
      ∏ i, ((μ (x i)).toReal * (if good (x i) then 0 else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i, ¬ good (x i)
    · rw [if_pos h]; symm; apply Finset.prod_eq_one; intro i _; rw [if_neg (h i)]
    · rw [if_neg h]; push Not at h; obtain ⟨i, hi⟩ := h
      symm; apply Finset.prod_eq_zero (Finset.mem_univ i); rw [if_pos hi]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (a : α) => (μ a).toReal * (if good a then 0 else 1))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs : ∑ a, (μ a).toReal * (if good a then (0 : ℝ) else 1) =
      1 - ∑ a, (μ a).toReal * (if good a then 1 else 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    calc _ = ∑ a, (μ a).toReal := by
          apply Finset.sum_congr rfl; intro a _
          split_ifs <;> ring
      _ = 1 := pmf_sum_one μ
  rw [hs]
  have h0 : 0 ≤ ∑ a, (μ a).toReal * (if good a then (0 : ℝ) else 1) :=
    Finset.sum_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
  rw [hs] at h0
  exact pow_le_pow_left₀ h0 (by linarith) R

end RA

theorem solution {α : Type} [Fintype α] (μ : PMF α) (good : α → Prop)
    (hμ : 1 / 2 < ∑ a, (μ a).toReal * (if good a then 1 else 0)) (R : ℕ) :
    ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) ≤
      (1 / 2) ^ R :=
  RA.amp μ good hμ R
