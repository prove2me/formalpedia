-- Prove2me | solution 1 for FoundationsML.ModelSelection.ridge_regularized_minimizer_unique_and_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:30.17517+00:00
-- url     : https://prove2.me/submissions/73359c76-1ea2-428b-add0-d498084bca37

import Mathlib

open Filter Topology

theorem solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (hF : ConvexOn ℝ Set.univ F) (lam : ℝ) (hlam : 0 < lam) :
    (∀ h₁ h₂ : E, (∀ g, F h₁ + lam * ‖h₁‖ ^ 2 ≤ F g + lam * ‖g‖ ^ 2) →
      (∀ g, F h₂ + lam * ‖h₂‖ ^ 2 ≤ F g + lam * ‖g‖ ^ 2) → h₁ = h₂) ∧
    ([FiniteDimensional ℝ E] → Continuous F → BddBelow (Set.range F) →
      ∃ h : E, ∀ g, F h + lam * ‖h‖ ^ 2 ≤ F g + lam * ‖g‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro h₁ h₂ hm₁ hm₂
    by_contra hne
    set m : E := (1 / 2 : ℝ) • h₁ + (1 / 2 : ℝ) • h₂
    have hFm : F m ≤ (1 / 2 : ℝ) * F h₁ + (1 / 2 : ℝ) * F h₂ := by
      have := hF.2 (Set.mem_univ h₁) (Set.mem_univ h₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul] using this
    have hpar : ‖h₁ + h₂‖ ^ 2 + ‖h₁ - h₂‖ ^ 2 =
        2 * (‖h₁‖ ^ 2 + ‖h₂‖ ^ 2) := parallelogram_law_with_norm ℝ h₁ h₂
    have hmnorm : ‖m‖ = (1 / 2 : ℝ) * ‖h₁ + h₂‖ := by
      have : m = (1 / 2 : ℝ) • (h₁ + h₂) := by simp [m, smul_add]
      rw [this, norm_smul]; norm_num
    have hpos : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsq : ‖m‖ ^ 2 < (1 / 2 : ℝ) * ‖h₁‖ ^ 2 + (1 / 2 : ℝ) * ‖h₂‖ ^ 2 := by
      rw [hmnorm]; nlinarith [mul_pos hpos hpos]
    have e1 := hm₁ m
    have e2 := hm₂ h₁
    nlinarith
  · intro _ hFc hFb
    obtain ⟨L, hL⟩ := hFb
    have hcont : Continuous (fun g : E => F g + lam * ‖g‖ ^ 2) := by fun_prop
    have htend : Tendsto (fun g : E => F g + lam * ‖g‖ ^ 2) (cocompact E) atTop := by
      have h1 : Tendsto (fun g : E => L + lam * ‖g‖ ^ 2) (cocompact E) atTop := by
        refine tendsto_atTop_add_const_left _ L ?_
        refine Tendsto.const_mul_atTop hlam ?_
        exact (tendsto_pow_atTop (two_ne_zero)).comp tendsto_norm_cocompact_atTop
      refine tendsto_atTop_mono (fun g => ?_) h1
      have := hL ⟨g, rfl⟩
      linarith
    obtain ⟨h, hh⟩ := hcont.exists_forall_le htend
    exact ⟨h, hh⟩
