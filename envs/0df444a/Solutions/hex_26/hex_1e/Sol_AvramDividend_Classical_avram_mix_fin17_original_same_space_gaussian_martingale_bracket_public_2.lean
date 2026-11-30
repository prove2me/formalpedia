-- Prove2me | solution 2 for AvramDividend.Classical.avram_mix_fin17_original_same_space_gaussian_martingale_bracket_public
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-13T00:31:06.311803+00:00
-- url     : https://prove2.me/submissions/0dc96e7a-4fed-4232-bf98-142c9de7ba5d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_33.hex_b0.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_truncated_residual
import Theorems.hex_3a.hex_9e.Thm_AvramDividend_Classical_avram_mix_gauss14_original_intrinsic_limit_rightCont_ae_adapted
import Theorems.hex_08.hex_82.Thm_AvramDividend_Classical_avram_mix_fin16_gaussian_residual_original_martingale_l1_public
import Theorems.hex_89.hex_2a.Thm_AvramDividend_Classical_avram_mix_fin16_gaussian_residual_original_bracket_l2_public
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

/-- Source-exact original Gaussian residual martingale and bracket,
requiring only the genuine original residual limit L2 square identity. -/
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
  obtain ⟨hInt, hMart⟩ :=
    avram_mix_fin16_gaussian_residual_original_martingale_l1_public
      X hX hFinite R hSource hAdapt
  have hBracket :=
    avram_mix_fin16_gaussian_residual_original_bracket_l2_public
      X hX hFinite R hSource hAdapt
  exact ⟨R, hSource, hAdapt, hInt, hMart, hBracket⟩
