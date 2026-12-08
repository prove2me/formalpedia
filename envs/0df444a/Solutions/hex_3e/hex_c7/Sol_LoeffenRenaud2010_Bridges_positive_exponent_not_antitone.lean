-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_exponent_not_antitone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:53:55.127657+00:00
-- url     : https://prove2.me/submissions/e86cedf3-e342-4a5f-b9a8-1a3943b49c91

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hψ : 0 < X.ψ θ) :
    ¬ ∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X.X t w) := by
  intro H
  letI : IsProbabilityMeasure P := X.isProbability
  have Hle : (∫ w, Real.exp (θ * X.X 1 w) ∂P) ≤ ∫ _w, (1 : ℝ) ∂P := by
    refine integral_mono_ae (X.laplace 1 θ hθ).1 (integrable_const _) ?_
    filter_upwards [H] with w hw
    have hz : X.X 1 w ≤ 0 := (hw zero_le_one).trans_eq (X.X_zero w)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hz)
  rw [(X.laplace 1 θ hθ).2] at Hle
  have hex : Real.exp (X.ψ θ) ≤ 1 := by
    simpa [SpectrallyNegativeLevy.ψ] using Hle
  exact (not_le_of_gt hψ) (Real.exp_le_one_iff.mp hex)
