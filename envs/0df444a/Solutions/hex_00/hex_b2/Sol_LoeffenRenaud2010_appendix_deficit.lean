-- Prove2me | solution 1 for LoeffenRenaud2010.appendix_deficit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:56:12.889037+00:00
-- url     : https://prove2.me/submissions/fa14ede2-6c13-49eb-aab4-419ecee47074

import Theorems.hex_7e.hex_95.Thm_LoeffenRenaud2010_Bridges_actual_avram_appendix_deficit_formula
import Theorems.hex_c6.hex_0c.Thm_LoeffenRenaud2010_Bridges_actual_avram_no_dividend_deficit_limit
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (φ : ℝ) (hφ : 0 < φ)
    (hroot : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ) :
    (∀ x ≥ (0 : ℝ),
      (∫ ω, LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0) ω ∂P) =
      x - (LoeffenRenaud2010.meanRate X) * LoeffenRenaud2010.integratedScale W x +
        q * (∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
        (q-φ*(LoeffenRenaud2010.meanRate X))/φ^2 * W x) ∧
    Tendsto (fun x : ℝ => ∫ ω,
      LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) ω ∂P)
        atTop (𝓝 0) := by
  obtain ⟨hI,hL⟩ := LoeffenRenaud2010.Bridges.actual_avram_no_dividend_deficit_limit X q hq hmean
  exact ⟨fun x hx => LoeffenRenaud2010.Bridges.actual_avram_appendix_deficit_formula
    X q φ hq hφ hroot W hW hmean x hx (hI x hx), hL⟩
