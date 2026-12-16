-- Prove2me | Definitions.hex_39.hex_f5.Def_Chemotaxis_Paper2_IntervalDomainSharpSemigroupEstimateData
-- name    : Chemotaxis_Paper2_IntervalDomainSharpSemigroupEstimateData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:38.305486+00:00
-- url     : https://prove2.me/theorems/39f56ece-6974-5a72-97d8-1f38d36061a1
-- title:
--   Spectral data for sharp Neumann semigroup estimates
-- statement:
--   These definitions introduce real Neumann cosine coefficients $c_n(u)$ for functions on $[0,1]$ and their complex counterparts. The coefficient domain requires $\sum_{n\ge0}|c_n(u)|^2<\infty$. The fractional domain requires square summability after application of the fractional spectral multiplier with unit shift. For a real sequence $c$, cosine reconstruction is defined on the real line and then restricted to the unit interval. With $\lambda_n=(n\pi)^2$, the reconstruction and shifted heat coefficients are
--   $$
--   \sum_{n\ge0}c_n\cos(n\pi x),\qquad e^{-t(\omega+\lambda_n)}c_n(u).
--   $$
--   The definitions also give a shifted divergence multiplier reconstructed in the same cosine basis, with a sine-series counterpart in physical space, a fractional spectral graph norm with unit shift, and a spectral Hölder norm that sums modewise contributions. The semigroup data use the coefficient $\ell^2$ norm at exponent $2$ and retain the physical seminorms at other exponents.
--
--   The definitions specify the domains, norms, and operators for the sharp spectral estimates at exponent $2$. They do not assert the corresponding full multiplier estimates at other exponents.
-- source:
--   Chemotaxis/Paper2/IntervalDomainSharpSemigroupEstimateData.lean, lines 48-132, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Definitions.hex_43.hex_df.Def_Chemotaxis_Paper2_IntervalDomainLemma21
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper2_IntervalSharpSpectralCalculus
import Definitions.hex_cc.hex_c8.Def_Chemotaxis_Paper2_IntervalSharpSpectralHolderEmbedding
import Definitions.hex_c8.hex_61.Def_Chemotaxis_Paper2_IntervalSharpSpectralPhysicalFractionalDivergenceL2
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.Paper2.IntervalDomainLemma21
open Chemotaxis.Paper2.IntervalSharpSpectralCalculus
open Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding
open Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2
/-- Real Neumann cosine coefficients of an interval point-function. -/
def intervalDomainSharpRealCoeff
    (u : intervalDomain.Point → ℝ) (n : ℕ) : ℝ :=
  cosineCoeffs (intervalDomainLift u) n
/-- The same coefficients in the complex scalar field used by the sharp
spectral calculus. -/
def intervalDomainSharpCoeff
    (u : intervalDomain.Point → ℝ) (n : ℕ) : ℂ :=
  intervalDomainSharpRealCoeff u n
/-- Honest `L²` coefficient-domain predicate for a point-function. -/
def IntervalDomainSharpCoeffL2 (u : intervalDomain.Point → ℝ) : Prop :=
  Summable fun n : ℕ => ‖intervalDomainSharpCoeff u n‖ ^ 2
/-- Honest shift-one fractional-domain predicate. -/
def IntervalDomainSharpFractionalMem
    (sigma : ℝ) (u : intervalDomain.Point → ℝ) : Prop :=
  Summable fun n : ℕ =>
    ‖shiftedSpectralFractionalCoeff 1 sigma
      (intervalDomainSharpCoeff u) n‖ ^ 2
/-- Ambient real cosine-series value for a real coefficient sequence. -/
def intervalDomainCosineCarrierValue (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, c n * cosineMode n x
/-- Real cosine-series carrier for a real coefficient sequence. -/
def intervalDomainCosineCarrier (c : ℕ → ℝ) : intervalDomain.Point → ℝ :=
  fun x => intervalDomainCosineCarrierValue c x.1
/-- Shifted heat coefficient in the real cosine carrier. -/
def intervalDomainSharpHeatCoeff
    (omega t : ℝ) (u : intervalDomain.Point → ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(shiftedNeumannEigenvalue omega n * t)) *
    intervalDomainSharpRealCoeff u n
/-- Divergence multiplier in the common real cosine carrier.  Its physical
counterpart is the sine series from
`intervalShiftOneFractionalFullHeatGradientValue`. -/
def intervalDomainSharpDivergenceCoeff
    (omega t : ℝ) (u : intervalDomain.Point → ℝ) (n : ℕ) : ℝ :=
  intervalShiftOneFractionalDivergenceAmp omega 0 t
    (intervalDomainSharpRealCoeff u) n
/-- Shifted Neumann heat flow in the common cosine-coordinate carrier. -/
def intervalDomainSharpHeatSemigroup
    (omega t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomain.Point → ℝ :=
  intervalDomainCosineCarrier (intervalDomainSharpHeatCoeff omega t u)
/-- Shifted divergence multiplier in the common cosine-coordinate carrier. -/
def intervalDomainSharpDivergenceSemigroup
    (omega t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomain.Point → ℝ :=
  intervalDomainCosineCarrier (intervalDomainSharpDivergenceCoeff omega t u)
/-- The genuine shift-one spectral graph norm of an interval point-function. -/
def intervalDomainShiftOneFractionalNorm
    (sigma : ℝ) (u : intervalDomain.Point → ℝ) : ℝ :=
  shiftedSpectralFractionalNorm 1 sigma (intervalDomainSharpCoeff u)
/-- The spectral Hölder coefficient norm controlled by the sharp embedding. -/
def intervalDomainSpectralHolderNorm
    (theta : ℝ) (u : intervalDomain.Point → ℝ) : ℝ :=
  ∑' n : ℕ, holderCoeffNorm theta (intervalDomainSharpCoeff u) n
/-- Non-degenerate interval semigroup data.  The sharp branch is selected at
`q = 2`; other exponents retain the old physical seminorm fields and are left
as the precise full-`Lᵖ` multiplier frontier. -/
def intervalDomainSharpSemigroupEstimateData (omega : ℝ) :
    SemigroupEstimateData intervalDomain where
  lpNorm := fun q u =>
    if q = 2 then coeffL2Norm (intervalDomainSharpCoeff u)
    else intervalDomainLpNorm q u
  vectorLpNorm := fun q u =>
    if q = 2 then coeffL2Norm (intervalDomainSharpCoeff u)
    else intervalDomainLpNorm q u
  fractionalNorm := fun sigma q u =>
    if q = 2 then intervalDomainShiftOneFractionalNorm sigma u
    else intervalDomainLpNorm q u
  semigroup := intervalDomainSharpHeatSemigroup omega
  divergenceSemigroup := intervalDomainSharpDivergenceSemigroup omega
  embeddingNorm := fun theta r _sigma u =>
    if r = 2 then intervalDomainSpectralHolderNorm theta u
    else intervalDomainLpNorm r u
end Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData
end
end


