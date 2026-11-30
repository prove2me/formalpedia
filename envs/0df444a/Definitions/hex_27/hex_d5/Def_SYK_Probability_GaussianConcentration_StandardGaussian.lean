-- Prove2me | Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
-- name    : SYK_Probability_GaussianConcentration_StandardGaussian
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:56:18.891412+00:00
-- url     : https://prove2.me/theorems/27d5b415-9de0-50db-9a08-d436e2f68271
-- title:
--   Standard Gaussian
-- statement:
--   Definitions and structural lemmas for Standard Gaussian, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
namespace SYK.GaussianConcentration
@[expose] noncomputable def standardGaussianMeasureOnEuclidean
    (ι : Type*) [Fintype ι] :
    Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2)
instance standardGaussianMeasureOnEuclidean_isProbability
    {ι : Type*} [Fintype ι] :
    IsProbabilityMeasure (standardGaussianMeasureOnEuclidean ι) := by
  unfold standardGaussianMeasureOnEuclidean
  exact Measure.isProbabilityMeasure_map
    (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable
instance isGaussian_pi_gaussianReal {ι : Type*} [Fintype ι] :
    IsGaussian (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  -- Transport `stdGaussian` back along the identification `toLp 2` (`map_pi_eq_stdGaussian`).
  have h : (Measure.pi fun _ : ι => gaussianReal 0 1) =
      (stdGaussian (EuclideanSpace ℝ ι)).map
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id.symm
  rw [h]
  infer_instance
instance standardGaussianMeasureOnEuclidean_isGaussian {ι : Type*} [Fintype ι] :
    IsGaussian (standardGaussianMeasureOnEuclidean ι) := by
  unfold standardGaussianMeasureOnEuclidean
  rw [show (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm from rfl]
  infer_instance
end SYK.GaussianConcentration


