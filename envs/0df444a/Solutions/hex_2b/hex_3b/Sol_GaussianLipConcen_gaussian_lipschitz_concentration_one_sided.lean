-- Prove2me | solution 1 for GaussianLipConcen.gaussian_lipschitz_concentration_one_sided
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:49.591868+00:00
-- url     : https://prove2.me/submissions/fbe30101-927e-49d9-bd43-31a15ac4b522

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_ce.hex_7a.Thm_GaussianLipConcen_lipschitz_cgf_bound
import Theorems.hex_7b.hex_6c.Thm_GaussianLipConcen_lipschitz_exp_centered_integrable_E
import Theorems.hex_01.hex_cc.Thm_chernoff_bound_subGaussian


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hn : 0 < n) (hL : 0 < L) (hf : LipschitzWith L f) (t : ℝ) (ht : 0 < t) :
    let μ := stdGaussianE n
    (μ {x | t ≤ f x - ∫ y, f y ∂μ}).toReal ≤ exp (-t^2 / (2 * (L : ℝ)^2)) := by
  let μ := stdGaussianE n
  haveI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  have h_cgf : ∀ s, cgf (fun x => f x - ∫ y, f y ∂μ) μ s ≤ s^2 * (L : ℝ)^2 / 2 :=
    fun s => lipschitz_cgf_bound hn hL hf s
  have h_int : ∀ s, Integrable (fun x => exp (s * (f x - ∫ y, f y ∂μ))) μ :=
    fun s => lipschitz_exp_centered_integrable_E hf s
  exact chernoff_bound_subGaussian (by positivity : 0 < (L : ℝ)) ht h_cgf h_int
end GaussianLipConcen
