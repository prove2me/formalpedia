-- Prove2me | Definitions.hex_cc.hex_54.Def_DatasetValuationPMI_Gaussian
-- name    : DatasetValuationPMI_Gaussian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:49.639847+00:00
-- url     : https://prove2.me/theorems/cc54add1-d3a9-5934-85e3-d3d235d913a5
-- title:
--   Gaussian posterior densities and the closed PMI expression
-- statement:
--   Defines the Lebesgue log density and density of a multivariate normal N(μ, Σ), the combined covariance (Σa⁻¹+Σb⁻¹−Σ0⁻¹)⁻¹ and mean of Corollary D.1, and the determinant/quadratic-form expression displayed there. Covariances are matrices over a finite coordinate type; the consuming theorem makes positive definiteness explicit.
-- source:
--   arXiv:2405.18253v4, Section D.3 and Corollary D.1, p. 38

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Matrix.PosDef

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

namespace DatasetValuationPMI

/-- The quadratic form `xᵀ Σ⁻¹ x`. -/
def gaussianQuadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (cov⁻¹ *ᵥ x)

/-- Log density, with respect to Lebesgue measure, of the nonsingular multivariate normal
`N(μ, Σ)`.  The theorem using it requires positive definite covariance, so the determinant and
inverse are genuinely defined. -/
def gaussianLogDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * Real.log (Matrix.det cov) -
    (1 / 2 : ℝ) * gaussianQuadratic cov (x - μ)

/-- The corresponding everywhere-positive density expression. -/
def gaussianDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (gaussianLogDensity μ cov x)

/-- The covariance `Σ̃` in Corollary D.1. -/
def combinedCovariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov₀ cova covb : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (cova⁻¹ + covb⁻¹ - cov₀⁻¹)⁻¹

/-- The mean `μ̃` in Corollary D.1. -/
def combinedMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ μa μb : ι → ℝ) (cov₀ cova covb : Matrix ι ι ℝ) : ι → ℝ :=
  combinedCovariance cov₀ cova covb *ᵥ
    (cova⁻¹ *ᵥ μa + covb⁻¹ *ᵥ μb - cov₀⁻¹ *ᵥ μ₀)

/-- The closed determinant/quadratic-form score displayed in Corollary D.1. -/
def gaussianPMIClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ μa μb : ι → ℝ) (cov₀ cova covb : Matrix ι ι ℝ) : ℝ :=
  let covtilde := combinedCovariance cov₀ cova covb
  let μtilde := combinedMean μ₀ μa μb cov₀ cova covb
  (1 / 2 : ℝ) *
    (Real.log ((Matrix.det cov₀ * Matrix.det covtilde) /
      (Matrix.det cova * Matrix.det covb)) +
    gaussianQuadratic cov₀ μ₀ + gaussianQuadratic covtilde μtilde -
    gaussianQuadratic cova μa - gaussianQuadratic covb μb)

end DatasetValuationPMI


