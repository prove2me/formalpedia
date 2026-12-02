-- Prove2me | solution 1 for GMCPBandit.Regret.lemma_EC_7_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:40:44.097123+00:00
-- url     : https://prove2.me/submissions/71d35b69-925d-4691-88e6-927c250bcad3

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory
namespace GMCPBandit.Regret

lemma l1_split' {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) :
    l1 u = l1 (restrictTo S u) + l1 (restrictTo Sᶜ u) := by
  classical
  unfold l1 restrictTo
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : j ∈ S <;> simp [h]

lemma dot_le_l1' {d : ℕ} (G u : Fin d → ℝ) (m : ℝ) (hG : ∀ j, |G j| ≤ m) :
    |G ⬝ᵥ u| ≤ m * l1 u := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hG j) (abs_nonneg _)

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (S : Finset (Fin d)) (L : (Fin d → ℝ) → ℝ)
    (G βs βh : Fin d → ℝ) (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (hsupp : ∀ j, j ∉ S → βs j = 0)
    (hopt : L βh + lam * l1 βh ≤ L βs + lam * l1 βs)
    (hconv : G ⬝ᵥ (βh - βs) ≤ L βh - L βs)
    (hgrad : ∀ j, |G j| ≤ lam / 2)
    (hcurv : l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) →
      c * l1 (restrictTo S (βh - βs)) ^ 2 ≤ L βh - L βs - G ⬝ᵥ (βh - βs)) :
    l1 (restrictTo Sᶜ (βh - βs)) ≤ 3 * l1 (restrictTo S (βh - βs)) ∧
      l1 (restrictTo S (βh - βs)) ≤ 6 * lam / c ∧ l1 (βh - βs) ≤ 24 * lam / c := by
  classical
  set u := βh - βs with hu
  set a := l1 (restrictTo S u)
  set bb := l1 (restrictTo Sᶜ u)
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hb0 : 0 ≤ bb := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hsplit : l1 u = a + bb := l1_split' S u
  -- ‖βs‖₁ = ∑_{S} |βs|, ‖βh‖₁ = ∑_S |βh| + bb
  have hs1 : l1 βs = ∑ j ∈ S, |βs j| := by
    unfold l1
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hj; simp [hsupp j hj]
  have hsplith := l1_split' S βh
  have hhS : l1 (restrictTo S βh) = ∑ j ∈ S, |βh j| := by
    unfold l1 restrictTo
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl (fun j hj => by simp [hj])
    · intro j _ hj; simp [hj]
  have hhSc : l1 (restrictTo Sᶜ βh) = bb := by
    unfold bb l1 restrictTo
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, hu, hsupp j hj]
  have haS : a = ∑ j ∈ S, |βh j - βs j| := by
    unfold a l1 restrictTo
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl (fun j hj => by simp [hj, hu])
    · intro j _ hj; simp [hj]
  have htri : ∑ j ∈ S, |βs j| - ∑ j ∈ S, |βh j| ≤ a := by
    rw [haS, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := abs_sub_abs_le_abs_sub (βs j) (βh j)
    rw [abs_sub_comm] at this; linarith
  have hGu : -(lam / 2 * (a + bb)) ≤ G ⬝ᵥ u := by
    have := dot_le_l1' G u (lam / 2) hgrad
    rw [hsplit] at this
    linarith [neg_abs_le (G ⬝ᵥ u)]
  have hdiff : L βh - L βs ≤ lam * (∑ j ∈ S, |βs j| - (∑ j ∈ S, |βh j| + bb)) := by
    rw [hsplith, hhS, hhSc, hs1] at hopt; nlinarith
  -- cone
  have hcone : bb ≤ 3 * a := by
    have h1 : -(lam / 2 * (a + bb)) ≤ lam * (∑ j ∈ S, |βs j| - (∑ j ∈ S, |βh j| + bb)) := by
      linarith
    have h2 : -(lam / 2 * (a + bb)) ≤ lam * (a - bb) := by
      have := mul_le_mul_of_nonneg_left htri hlam.le
      nlinarith
    have h3 : lam * bb ≤ lam * (3 * a) := by nlinarith
    exact le_of_mul_le_mul_left h3 hlam
  have hcur := hcurv hcone
  have hq : c * a ^ 2 ≤ 6 * lam * a := by
    have h1 : c * a ^ 2 ≤ lam * (a - bb) + lam / 2 * (a + bb) := by
      have := mul_le_mul_of_nonneg_left htri hlam.le
      nlinarith
    nlinarith
  have hA : a ≤ 6 * lam / c := by
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hc]
      have : c * a * a ≤ 6 * lam * a := by nlinarith
      nlinarith [le_of_mul_le_mul_right this hpos]
  refine ⟨hcone, hA, ?_⟩
  rw [hsplit]
  have : 24 * lam / c = 4 * (6 * lam / c) := by ring
  rw [this]; linarith
