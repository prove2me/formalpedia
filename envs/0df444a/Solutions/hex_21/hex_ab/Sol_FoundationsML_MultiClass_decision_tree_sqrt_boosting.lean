-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_sqrt_boosting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:46.619165+00:00
-- url     : https://prove2.me/submissions/ec244dd8-8991-4a3f-b703-778b83f464d6

import Mathlib
import Theorems.hex_89.hex_d8.Thm_FoundationsML_MultiClass_decision_tree_sqrt_criterion_recurrence

open FoundationsML.MultiClass

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ t → n t ≤ t)
    (w q : (t : ℕ) → Fin (n t) → ℝ) (hw0 : ∀ t l, 0 ≤ w t l) (hw1 : ∀ t, ∑ l, w t l = 1)
    (hq0 : ∀ t l, 0 ≤ q t l) (hq1 : ∀ t l, q t l ≤ 1)
    (hstep : ∀ t, 1 ≤ t → ∀ l : Fin (n t),
      ∑ l', w (t + 1) l' * (2 * Real.sqrt (q (t + 1) l' * (1 - q (t + 1) l'))) ≤
        ∑ l', w t l' * (2 * Real.sqrt (q t l' * (1 - q t l'))) -
          w t l * (γ ^ 2 * (1 - 2 * q t l) ^ 2 * Real.sqrt (q t l * (1 - q t l)) / 2 +
            2 * γ ^ 2 * Real.sqrt (q t l * (1 - q t l)) ^ 3)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (1 / ε) ^ (4 / γ ^ 2) ≤ (t : ℝ) →
      ∑ l, w t l * min (q t l) (1 - q t l) ≤
          ∑ l, w t l * (2 * Real.sqrt (q t l * (1 - q t l))) ∧
        ∑ l, w t l * (2 * Real.sqrt (q t l * (1 - q t l))) ≤ ε := by
  set G : ℕ → ℝ := fun t => ∑ l, w t l * (2 * Real.sqrt (q t l * (1 - q t l))) with hGdef
  have ha0 : ∀ t l, 0 ≤ q t l * (1 - q t l) := fun t l =>
    mul_nonneg (hq0 t l) (by linarith [hq1 t l])
  have hG0 : ∀ t, 0 ≤ G t := fun t =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hw0 t l) (by positivity)
  -- 2 √(q(1-q)) ≤ 1
  have hsqle : ∀ t l, 2 * Real.sqrt (q t l * (1 - q t l)) ≤ 1 := by
    intro t l
    have h1 : q t l * (1 - q t l) ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (q t l - 1 / 2)]
    have := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by norm_num)] at this
    linarith
  have hG1 : G 1 ≤ 1 := by
    calc G 1 ≤ ∑ l, w 1 l * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hsqle 1 l) (hw0 1 l)
      _ = 1 := by simp [hw1]
  -- min(q,1-q) ≤ 2 √(q(1-q))
  have hmin : ∀ t l, min (q t l) (1 - q t l) ≤ 2 * Real.sqrt (q t l * (1 - q t l)) := by
    intro t l
    set m := min (q t l) (1 - q t l)
    have hm0 : 0 ≤ m := le_min (hq0 t l) (by linarith [hq1 t l])
    have hm2 : m ^ 2 ≤ q t l * (1 - q t l) := by
      have h1 : m ≤ q t l := min_le_left _ _
      have h2 : m ≤ 1 - q t l := min_le_right _ _
      nlinarith [mul_le_mul h1 h2 hm0 (hq0 t l)]
    have := Real.sqrt_le_sqrt hm2
    rw [Real.sqrt_sq hm0] at this
    linarith [Real.sqrt_nonneg (q t l * (1 - q t l))]
  -- recurrence in the form of the imported lemma
  have hrec : ∀ t : ℕ, 1 ≤ t → ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      G (t + 1) ≤ G t - (γ ^ 2 * (1 - 2 * r) ^ 2 * G t / (4 * t) +
        γ ^ 2 * (r * (1 - r)) * G t / t) := by
    intro t ht
    have htpos : (0:ℝ) < t := by exact_mod_cast ht
    have hne : (Finset.univ : Finset (Fin (n t))).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hw1 t
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have hnpos : (0:ℝ) < n t := by
      have : 0 < Fintype.card (Fin (n t)) := Finset.card_pos.2 hne
      simp at this; exact_mod_cast this
    have hnt : (n t : ℝ) ≤ t := by exact_mod_cast hn t ht
    -- pigeonhole: some leaf has 2 w √a ≥ G t / n t
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin (n t))), G t / n t ≤
        ∑ i ∈ (Finset.univ : Finset (Fin (n t))), w t i * (2 * Real.sqrt (q t i * (1 - q t i))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hnpos.ne']
    obtain ⟨l, -, hl⟩ := Finset.exists_le_of_sum_le hne hsum
    have hl' : G t / (2 * t) ≤ w t l * Real.sqrt (q t l * (1 - q t l)) := by
      have : G t / t ≤ G t / n t := div_le_div_of_nonneg_left (hG0 t) hnpos hnt
      have e : G t / (2 * t) = (G t / t) / 2 := by ring
      rw [e]; linarith
    refine ⟨q t l, hq0 t l, hq1 t l, ?_⟩
    have hs := hstep t ht l
    set s := Real.sqrt (q t l * (1 - q t l)) with hsdef
    have hss : s ^ 2 = q t l * (1 - q t l) := Real.sq_sqrt (ha0 t l)
    have hb1 : γ ^ 2 * (1 - 2 * q t l) ^ 2 * G t / (4 * t) ≤
        w t l * (γ ^ 2 * (1 - 2 * q t l) ^ 2 * s / 2) := by
      have e : γ ^ 2 * (1 - 2 * q t l) ^ 2 * G t / (4 * t) =
          (γ ^ 2 * (1 - 2 * q t l) ^ 2 / 2) * (G t / (2 * t)) := by field_simp; ring
      have e2 : w t l * (γ ^ 2 * (1 - 2 * q t l) ^ 2 * s / 2) =
          (γ ^ 2 * (1 - 2 * q t l) ^ 2 / 2) * (w t l * s) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left hl' (by positivity)
    have hb2 : γ ^ 2 * (q t l * (1 - q t l)) * G t / t ≤ w t l * (2 * γ ^ 2 * s ^ 3) := by
      have e : γ ^ 2 * (q t l * (1 - q t l)) * G t / t =
          (2 * γ ^ 2 * (q t l * (1 - q t l))) * (G t / (2 * t)) := by field_simp
      have e2 : w t l * (2 * γ ^ 2 * s ^ 3) = (2 * γ ^ 2 * (q t l * (1 - q t l))) * (w t l * s) := by
        rw [← hss]; ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left hl' (by have := ha0 t l; positivity)
    change G (t + 1) ≤ G t - w t l * (γ ^ 2 * (1 - 2 * q t l) ^ 2 * s / 2 + 2 * γ ^ 2 * s ^ 3) at hs
    nlinarith
  intro ε hε0 hε1 t ht htbig
  refine ⟨Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hmin t l) (hw0 t l), ?_⟩
  exact (decision_tree_sqrt_criterion_recurrence γ hγ0 hγ1 G hG0 hG1 hrec).2.2.1 ε hε0 hε1 t ht htbig
