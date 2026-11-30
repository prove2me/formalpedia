-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_capped_test_global_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:15:23.643494+00:00
-- url     : https://prove2.me/submissions/4427f4be-fc60-44f3-bce9-ea01f68eaca6

import Mathlib
import Theorems.hex_2b.hex_a9.Thm_AvramDividend_Classical_avram_locmoll_band_compact_secant
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0) (B : ℝ) (hB : 0 ≤ B) :
    let f : ℝ → ℝ := fun y => g (min y B)
    Continuous f ∧ ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      (∀ y, |f y| ≤ M) ∧ (∀ a b, b ≤ a → |f a - f b| ≤ K * (a - b)) := by 
  let c : ℝ → ℝ := fun y => max 0 (min y B)
  have hc : ∀ y, c y ∈ Icc 0 B := fun y => ⟨le_max_left _ _, max_le hB (min_le_right _ _)⟩
  have he : ∀ y, g (min y B) = g (c y) := by
    intro y
    by_cases h : 0 ≤ min y B
    · simp [c,max_eq_right h]
    · rw [show c y = 0 from max_eq_left (le_of_not_ge h),hZero _ (le_of_not_ge h),hZero 0 le_rfl]
  obtain ⟨M,hM⟩ := (isCompact_Icc.image hg.continuous.norm : IsCompact ((fun z : ℝ => ‖g z‖) '' Icc 0 B)).bddAbove
  obtain ⟨K,hK,hLip⟩ := avram_locmoll_band_compact_secant g hg B
  refine ⟨hg.continuous.comp (continuous_id.min continuous_const),max M 0,K,le_max_right _ _,hK,?_,?_⟩
  · intro y
    dsimp only
    rw [he]
    exact (hM ⟨c y,hc y,rfl⟩).trans (le_max_left _ _)
  · intro a b hab
    dsimp only
    rw [he,he]
    have hmono : c b ≤ c a := max_le_max le_rfl (min_le_min hab le_rfl)
    have hd : c a - c b ≤ a - b := by
      dsimp [c]
      simp only [min_def,max_def]
      split_ifs <;> linarith
    have h := hLip (c a) (hc a) (c b) (hc b)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hd hK)
