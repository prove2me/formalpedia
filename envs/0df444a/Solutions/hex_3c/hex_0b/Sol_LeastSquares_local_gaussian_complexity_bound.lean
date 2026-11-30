-- Prove2me | solution 1 for LeastSquares.local_gaussian_complexity_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:39.128856+00:00
-- url     : https://prove2.me/submissions/fb720b3e-c403-4af3-a38d-bd02299287d2

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_27.hex_c9.Thm_LeastSquares_localizedBall_diam
import Theorems.hex_84.hex_c2.Thm_LeastSquares_integral_abs_sup_le_two_mul_integral_sup_of_starShaped
import Theorems.hex_c0.hex_cd.Thm_LeastSquares_dudley_empiricalProcess
import Theorems.hex_31.hex_88.Thm_LeastSquares_localizedBall_isStarShaped

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (hn : 0 < n) (H : Set (X → ℝ))
    (δ : ℝ) (hδ : 0 < δ) (x : Fin n → X)
    (hH_star : IsStarShaped H)
    -- Hypotheses for Dudley application
    (hH_tb : TotallyBounded (empiricalMetricImage n x '' localizedBall H δ x))
    (hfinite : entropyIntegralENNReal (empiricalMetricImage n x '' localizedBall H δ x) (2*δ) ≠ ⊤)
    (hcont : ∀ w, Continuous (fun (v : ↥(empiricalMetricImage n x '' localizedBall H δ x)) =>
      innerProductProcess n v.1 w))
    -- Integrability hypotheses for the |Z| ≤ 2·sup Z bound
    (hint_pos : Integrable (fun w => ⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w)
      (stdGaussianPi n))
    (hint_neg : Integrable (fun w => ⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w)
      (stdGaussianPi n)) :
    LocalGaussianComplexity n H δ x ≤
    (24 * Real.sqrt 2) / Real.sqrt n * entropyIntegral (empiricalMetricImage n x '' localizedBall H δ x) (2*δ) := by
  let G := localizedBall H δ x
  let Gx := empiricalMetricImage n x '' G
  let μ := stdGaussianPi n
  haveI : IsProbabilityMeasure μ := stdGaussianPi_isProbabilityMeasure
  have hG_star : IsStarShaped G := localizedBall_isStarShaped n H δ (le_of_lt hδ) x hH_star
  have h0_G : (0 : X → ℝ) ∈ G := hG_star.1
  have hD : 0 < 2 * δ := by linarith
  have hdiam : Metric.diam Gx ≤ 2 * δ := localizedBall_diam n H δ (le_of_lt hδ) x
  have h0_center : ∀ i, (0 : X → ℝ) (x i) = 0 := fun _ => rfl
  unfold LocalGaussianComplexity
  have h_abs_bound := integral_abs_sup_le_two_mul_integral_sup_of_starShaped n G x hG_star hint_pos hint_neg
  have h_dudley := dudley_empiricalProcess n hn x G hH_tb (2*δ) hD hdiam
    (0 : X → ℝ) h0_G h0_center hfinite hcont
  calc ∫ w, ⨆ h ∈ G, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| ∂μ
      = ∫ w, ⨆ h ∈ G, |empiricalProcess n x h w| ∂μ := by congr 1
    _ ≤ 2 * ∫ w, ⨆ h ∈ G, empiricalProcess n x h w ∂μ := h_abs_bound
    _ ≤ 2 * ((12 * Real.sqrt 2) * (1 / Real.sqrt n) * entropyIntegral Gx (2*δ)) := by
        apply mul_le_mul_of_nonneg_left h_dudley (by norm_num : (0 : ℝ) ≤ 2)
    _ = (24 * Real.sqrt 2) / Real.sqrt n * entropyIntegral Gx (2*δ) := by ring
end LeastSquares
