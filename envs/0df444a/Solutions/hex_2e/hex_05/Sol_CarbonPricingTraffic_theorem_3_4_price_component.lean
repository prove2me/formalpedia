-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_4_price_component
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:11:53.094735+00:00
-- url     : https://prove2.me/submissions/26bf501a-e9e9-4a1d-a7ed-0a90969b2ef4

import Mathlib

theorem solution {J : Type} [Fintype J] [DecidableEq J] (M v lam : J → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hlam : ∀ j, 0 ≤ lam j ∧ lam j ≤ M j)
    (hmax : ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j ∧ μ j ≤ M j) → ∑ j, μ j * v j ≤ ∑ j, lam j * v j) :
    (∀ j, 0 ≤ lam j * v j) ∧ ∀ j, 0 < v j → lam j = M j := by
  have key : ∀ j, ∀ t : ℝ, 0 ≤ t → t ≤ M j → (t - lam j) * v j ≤ 0 := by
    intro j t ht0 htM
    set μ : J → ℝ := fun k => if k = j then t else lam k with hμ
    have hμbox : ∀ k, 0 ≤ μ k ∧ μ k ≤ M k := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [hμ, ht0, htM]
      · simp [hμ, hk, hlam k]
    have h := hmax μ hμbox
    have hdiff : ∑ k, μ k * v k - ∑ k, lam k * v k = (t - lam j) * v j := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ k, μ k * v k - lam k * v k = if k = j then (t - lam j) * v j else 0 := by
        intro k
        by_cases hk : k = j
        · subst hk; simp [hμ]; ring
        · simp [hμ, hk]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith
  refine ⟨fun j => ?_, fun j hv => ?_⟩
  · have := key j 0 le_rfl (hM j)
    linarith
  · have := key j (M j) (hM j) le_rfl
    have hle : M j ≤ lam j := by
      by_contra h
      push Not at h
      have : 0 < (M j - lam j) * v j := mul_pos (by linarith) hv
      linarith
    exact le_antisymm (hlam j).2 hle
