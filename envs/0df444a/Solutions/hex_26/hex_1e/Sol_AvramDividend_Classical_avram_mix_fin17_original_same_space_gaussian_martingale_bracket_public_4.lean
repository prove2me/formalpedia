-- Prove2me | solution 4 for AvramDividend.Classical.avram_mix_fin17_original_same_space_gaussian_martingale_bracket_public
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-14T18:28:43.313743+00:00
-- url     : https://prove2.me/submissions/7d153042-b116-4bec-8bf9-1f4301154ab5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_33.hex_b0.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_truncated_residual
import Theorems.hex_3a.hex_9e.Thm_AvramDividend_Classical_avram_mix_gauss14_original_intrinsic_limit_rightCont_ae_adapted
import Theorems.hex_08.hex_82.Thm_AvramDividend_Classical_avram_mix_fin16_gaussian_residual_original_martingale_l1_public
import Theorems.hex_ef.hex_29.Thm_AvramDividend_Classical_avram_a21_original_limit_gaussian_zero_time_square_moment_20261113
import Theorems.hex_20.hex_58.Thm_AvramDividend_Classical_avram_a21_original_limit_gaussian_positive_time_square_moment_20261113
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤) :
    ∃ R : ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Tendsto
          (fun k : ℕ =>
            avram_p4_h_gaussian_intrinsic_truncated_residual X k t ω)
          atTop (nhds (R t ω))) ∧
      (∀ t : ℝ≥0,
        AEStronglyMeasurable[𝓕.rightCont t] (R t) P) ∧
      (∀ t : ℝ≥0, Integrable (R t) P) ∧
      (∀ s t : ℝ≥0, s ≤ t →
        ∀ᵐ ω ∂P,
          condExp (𝓕.rightCont s) P (R t) ω = R s ω) ∧
      (∀ t : ℝ≥0,
        Integrable (fun ω => (R t ω) ^ 2) P ∧
        (∫ ω, (R t ω) ^ 2 ∂P) = (t : ℝ) * X.σ ^ 2) := by
  obtain ⟨R, hR, hAdapt⟩ :=
    avram_mix_gauss14_original_intrinsic_limit_rightCont_ae_adapted
      X hFinite
  have hSource : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun k : ℕ =>
        avram_p4_h_gaussian_intrinsic_truncated_residual X k t ω)
        atTop (nhds (R t ω)) := by
    filter_upwards [hR] with ω hω
    exact hω.1
  obtain ⟨hInt, hCond⟩ :=
    avram_mix_fin16_gaussian_residual_original_martingale_l1_public
      X hX hFinite R hSource hAdapt
  refine ⟨R, hSource, hAdapt, hInt, hCond, ?_⟩
  intro t
  by_cases ht0 : t = 0
  · subst t
    simpa using
      (avram_a21_original_limit_gaussian_zero_time_square_moment_20261113
        X hX hFinite R hSource)
  · have ht : 0 < t := lt_of_le_of_ne
      (by positivity : 0 ≤ t) (Ne.symm ht0)
    exact
      avram_a21_original_limit_gaussian_positive_time_square_moment_20261113
        X hX hFinite R hSource t ht
