-- Prove2me | solution 1 for AvramDividend.Classical.unbounded_tilted_scale_log_concavity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-25T07:13:07.37337+00:00
-- url     : https://prove2.me/submissions/8c1860a2-1ed9-4bb5-9eac-328fcd6b4c2d

import Theorems.hex_bb.hex_6e.Thm_AvramDividend_Classical_unbounded_scale_log_concavity_core
import Theorems.hex_14.hex_6d.Thm_AvramDividend_Classical_esscher_tilted_log_concave_of_scale_log_concave
import Theorems.hex_e5.hex_05.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_unbounded_variation

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation)
    (φ : ℝ) (hφ : 0 < φ) (hroot : X.ψ φ = q)
    (V : ℝ → ℝ)
    (hV : ∀ x : ℝ, 0 < x → V x = Real.exp (-(φ * x)) * W x)
    (hVdiff : ∀ x : ℝ, 0 < x → HasDerivAt V (deriv V x) x) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => Real.log (V x)) := by
  have hWpos : ∀ x : ℝ, 0 < x → 0 < W x :=
    scaleFunction_strict_pos_of_unbounded_variation X q W hW hnbv
  have hWconcave : ConcaveOn ℝ (Ioi (0 : ℝ))
      (fun x : ℝ => Real.log (W x)) :=
    unbounded_scale_log_concavity_core X q hq W hW hnbv
  exact esscher_tilted_log_concave_of_scale_log_concave φ W V hWpos hV hWconcave
