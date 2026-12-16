-- Prove2me | Definitions.hex_43.hex_df.Def_Chemotaxis_Paper2_IntervalDomainLemma21
-- name    : Chemotaxis_Paper2_IntervalDomainLemma21
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:41:40.283803+00:00
-- url     : https://prove2.me/theorems/43df47cf-2a9b-5dc6-b10c-80af250e2885
-- title:
--   Reflected heat operators and fractional cosine energies
-- statement:
--   The definitions on $[0,1]$ include the $L^q$ seminorm evaluated using zero extension and interval measure, the reflected Neumann heat operator restricted to the interval and its spatial derivative as the one-dimensional divergence operator. The scalar and vector seminorms use the same interval $L^q$ expression, as does the designated fractional norm in the collection of operators for semigroup estimates. For complex cosine coefficients $a_n$ and eigenvalues $\lambda_n=(n\pi)^2$, the spectral definitions are
--   $$
--   E_\sigma(a)=\sum_{n\ge0}(\lambda_n^\sigma)^2|a_n|^2,\qquad E_0^{\mathrm{unw}}(a)=\sum_{n\ge0}|a_n|^2,\qquad N_\sigma(a)=\sqrt{E_\sigma(a)},\qquad b_n(t)=(e^{-t\lambda_n}-1)a_n.
--   $$
--   Square-summable sequences are identified with elements of $\ell^2$ and reconstructed in interval $L^2$ using the normalized Neumann cosine basis. The auxiliary bounds are $1-e^{-x}\le x$ for real $x$ and $|e^{-x}-1|\le x^\sigma$ for $x\ge0$ and $0<\sigma\le1$. For $t>0$, $\lambda\ge0$ and $0<\sigma\le1$, they give $|e^{-t\lambda}-1|\le t^\sigma\lambda^\sigma$ and $|(e^{-t\lambda}-1)a|^2\le(t^\sigma\lambda^\sigma)^2|a|^2$ for every $a\in\mathbb C$. In this time and exponent range, explicit summability of the weighted energy series implies square summability of $b(t)$.
--
--   The definitions and bounds make it possible to reconstruct the spectral difference $S(t)-I$ in interval $L^2$ from coefficients of finite fractional energy.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLemma21.lean, lines 38-642, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fe.hex_52.Def_Chemotaxis_PDE_Interval_HeatKernelGradientEstimates
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open scoped ENNReal lp
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLemma21
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
/-- The `LpSeminorm` used for interval-domain functions through the concrete
zero-extension `intervalDomainLift`. -/
def intervalDomainLpNorm (q : ℝ) (u : intervalDomain.Point → ℝ) : ℝ :=
  lpNorm (intervalDomainLift u) (ENNReal.ofReal q) (intervalMeasure 1)
/-- The restricted reflected heat operator as an interval-domain point
function.  This is the H0.1 helper operator on the unit interval. -/
def intervalDomainHeatSemigroup
    (t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomain.Point → ℝ :=
  fun x => intervalSemigroupOperator 1 t (intervalDomainLift u) x.1
/-- The one-dimensional divergence semigroup field represented by the spatial
derivative of the concrete interval heat helper. -/
def intervalDomainHeatDivergenceSemigroup
    (t : ℝ) (u : intervalDomain.Point → ℝ) :
    intervalDomain.Point → ℝ :=
  fun x =>
    deriv
      (fun z : ℝ =>
        intervalSemigroupOperator 1 t (intervalDomainLift u) z) x.1
/-- Concrete interval-domain semigroup estimate data backed by the proved
heat-kernel operators.  The remaining abstract Paper2 lemma fields are not
assumed here; they must be proved from the displayed operators. -/
def intervalDomainSemigroupEstimateData :
    SemigroupEstimateData intervalDomain where
  lpNorm := intervalDomainLpNorm
  vectorLpNorm := intervalDomainLpNorm
  fractionalNorm := fun _ q u => intervalDomainLpNorm q u
  semigroup := intervalDomainHeatSemigroup
  divergenceSemigroup := intervalDomainHeatDivergenceSemigroup
  embeddingNorm := fun _ r _ u => intervalDomainLpNorm r u
/-- Elementary bound used for fractional time regularity:
`1 - exp(-x) ≤ x` on the nonnegative half-line. -/
theorem one_sub_exp_neg_le_self (x : ℝ) :
    1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith
/-- For `0 < σ ≤ 1`, the heat multiplier difference is bounded by the
fractional power of the time-frequency product. -/
theorem abs_exp_neg_sub_one_le_rpow
    {x sigma : ℝ} (hx : 0 ≤ x) (hsigma_pos : 0 < sigma)
    (hsigma_le : sigma ≤ 1) :
    |Real.exp (-x) - 1| ≤ x ^ sigma := by
  have hexp_le_one : Real.exp (-x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hexp_le_one)]
  by_cases hx_le_one : x ≤ 1
  · have hbasic : 1 - Real.exp (-x) ≤ x :=
      one_sub_exp_neg_le_self x
    have hx_pow : x ≤ x ^ sigma := by
      have hpow : x ^ (1 : ℝ) ≤ x ^ sigma :=
        Real.rpow_le_rpow_of_exponent_ge' hx hx_le_one
          (le_of_lt hsigma_pos) hsigma_le
      simpa [Real.rpow_one] using hpow
    have hneg : -(Real.exp (-x) - 1) = 1 - Real.exp (-x) := by ring
    rw [hneg]
    exact hbasic.trans hx_pow
  · have hone_le_x : 1 ≤ x := le_of_not_ge hx_le_one
    have hone_le_pow : 1 ≤ x ^ sigma :=
      Real.one_le_rpow hone_le_x (le_of_lt hsigma_pos)
    have hdiff_le_one : 1 - Real.exp (-x) ≤ 1 := by
      have hnonneg : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
      linarith
    have hneg : -(Real.exp (-x) - 1) = 1 - Real.exp (-x) := by ring
    rw [hneg]
    exact hdiff_le_one.trans hone_le_pow
/-- Rescaled form of `abs_exp_neg_sub_one_le_rpow`, suitable for spectral
coefficients with eigenvalue `λ`. -/
theorem heat_time_multiplier_difference_le_fractional
    {lambda t sigma : ℝ} (hlambda : 0 ≤ lambda) (ht : 0 < t)
    (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1) :
    |Real.exp (-(t * lambda)) - 1| ≤ t ^ sigma * lambda ^ sigma := by
  have htl_nonneg : 0 ≤ t * lambda := mul_nonneg (le_of_lt ht) hlambda
  have h :=
    abs_exp_neg_sub_one_le_rpow
      (x := t * lambda) (sigma := sigma) htl_nonneg
      hsigma_pos hsigma_le
  rwa [Real.mul_rpow (le_of_lt ht) hlambda] at h
/-- Single-coefficient form of the fractional `S(t)-I` multiplier estimate. -/
theorem spectralCoeff_heat_difference_sq_le
    {lambda t sigma : ℝ} {a : ℂ}
    (hlambda : 0 ≤ lambda) (ht : 0 < t)
    (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1) :
    ‖(((Real.exp (-(t * lambda)) - 1 : ℝ) : ℂ) * a)‖ ^ 2 ≤
      ((t ^ sigma * lambda ^ sigma) ^ 2) * ‖a‖ ^ 2 := by
  have habs :=
    heat_time_multiplier_difference_le_fractional
      (lambda := lambda) (t := t) (sigma := sigma)
      hlambda ht hsigma_pos hsigma_le
  have hscale_nonneg : 0 ≤ t ^ sigma * lambda ^ sigma := by
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
      (Real.rpow_nonneg hlambda _)
  have hnorm_nonneg : 0 ≤ ‖a‖ := norm_nonneg a
  have hmul :
      |Real.exp (-(t * lambda)) - 1| * ‖a‖ ≤
        (t ^ sigma * lambda ^ sigma) * ‖a‖ :=
    mul_le_mul_of_nonneg_right habs hnorm_nonneg
  have hlhs_nonneg :
      0 ≤ |Real.exp (-(t * lambda)) - 1| * ‖a‖ :=
    mul_nonneg (abs_nonneg _) hnorm_nonneg
  have hrhs_nonneg :
      0 ≤ (t ^ sigma * lambda ^ sigma) * ‖a‖ :=
    mul_nonneg hscale_nonneg hnorm_nonneg
  calc
    ‖(((Real.exp (-(t * lambda)) - 1 : ℝ) : ℂ) * a)‖ ^ 2
        =
          (|Real.exp (-(t * lambda)) - 1| * ‖a‖) ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ((t ^ sigma * lambda ^ sigma) * ‖a‖) ^ 2 := by
            nlinarith
    _ = ((t ^ sigma * lambda ^ sigma) ^ 2) * ‖a‖ ^ 2 := by
            ring
/-- Spectral fractional coefficient energy for the unit-interval Neumann
cosine spectrum.  The value is meaningful when the displayed series is
summable; the theorems below keep that summability hypothesis explicit. -/
def spectralCoeffFractionalEnergy (sigma : ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ,
    (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2
/-- The unweighted coefficient `ℓ²` energy. -/
def spectralCoeffL2Energy (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ ^ 2
/-- Square-root form of the spectral fractional coefficient energy. -/
def spectralCoeffFractionalNorm (sigma : ℝ) (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (spectralCoeffFractionalEnergy sigma a)
/-- Under finite fractional coefficient energy, the coefficient series for
`S(t)-I` is summable. -/
theorem spectralCoeff_heat_difference_sq_summable
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    Summable fun n : ℕ =>
      ‖(((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) *
        a n)‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    ?_
    (henergy.mul_left ((t ^ sigma) ^ 2))
  intro n
  have hlambda : 0 ≤ unitIntervalCosineEigenvalue n := by
    dsimp [unitIntervalCosineEigenvalue]
    positivity
  have hterm :=
    spectralCoeff_heat_difference_sq_le
      (lambda := unitIntervalCosineEigenvalue n) (t := t)
      (sigma := sigma) (a := a n)
      hlambda ht hsigma_pos hsigma_le
  calc
    ‖(((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) *
        a n)‖ ^ 2
        ≤
          ((t ^ sigma * unitIntervalCosineEigenvalue n ^ sigma) ^ 2) *
            ‖a n‖ ^ 2 :=
            hterm
    _ =
          (t ^ sigma) ^ 2 *
            ((unitIntervalCosineEigenvalue n ^ sigma) ^ 2 *
              ‖a n‖ ^ 2) := by
            ring
/-- Package an explicitly square-summable coefficient sequence as an `ℓ²`
sequence. -/
def cosineCoeffLp2 (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) : ℓ²(ℕ, ℂ) := by
  refine ⟨a, ?_⟩
  change Memℓp (a : PreLp (fun _ : ℕ => ℂ)) (2 : ℝ≥0∞)
  simpa [Memℓp] using ha
/-- Reconstruct an interval `L²` vector from square-summable normalized cosine
coefficients. -/
def unitIntervalCosineLpFromCoeffs
    (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Lp ℂ 2 (intervalMeasure 1) :=
  unitIntervalCosineHilbertBasis.repr.symm (cosineCoeffLp2 a ha)
/-- Spectral heat multiplier difference on normalized cosine coefficients. -/
def spectralHeatDifferenceCoeff (t : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((Real.exp (-(t * unitIntervalCosineEigenvalue n)) - 1 : ℝ) : ℂ) * a n
/-- The heat-difference coefficient sequence is square-summable under finite
fractional coefficient energy. -/
theorem spectralHeatDifferenceCoeff_l2_summable
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    Summable fun n : ℕ => ‖spectralHeatDifferenceCoeff t a n‖ ^ 2 := by
  simpa [spectralHeatDifferenceCoeff] using
    spectralCoeff_heat_difference_sq_summable
      (a := a) ht hsigma_pos hsigma_le henergy
/-- Reconstructed interval `L²` vector for the spectral difference
`S(t) - I`. -/
def unitIntervalCosineHeatDifferenceLpFromCoeffs
    {t sigma : ℝ} (a : ℕ → ℂ)
    (ht : 0 < t) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (henergy :
      Summable fun n : ℕ =>
        (unitIntervalCosineEigenvalue n ^ sigma) ^ 2 * ‖a n‖ ^ 2) :
    Lp ℂ 2 (intervalMeasure 1) :=
  unitIntervalCosineLpFromCoeffs (spectralHeatDifferenceCoeff t a)
    (spectralHeatDifferenceCoeff_l2_summable
      a ht hsigma_pos hsigma_le henergy)
end Chemotaxis.Paper2.IntervalDomainLemma21
end
end


