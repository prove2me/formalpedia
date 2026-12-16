-- Prove2me | Definitions.hex_c7.hex_2e.Def_Chemotaxis_PDE_Interval_HeatKernelLpEstimates
-- name    : Chemotaxis_PDE_Interval_HeatKernelLpEstimates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:28:57.120777+00:00
-- url     : https://prove2.me/theorems/c72efce2-d32d-53da-b296-ab111d4af1ad
-- title:
--   Finite Gaussian norms and differentiation of the Neumann cosine heat series
-- statement:
--   This collection defines a closed-form expression for the finite $L^p$ size of the heat kernel on $\mathbb R$. For $t>0$ and $0<p<\infty$, the expression is $(4\pi t)^{-1/2}(4\pi t/p)^{1/(2p)}$. For these parameters, the $p$th powers of the absolute values of both the kernel and $y\mapsto G_t(x-y)$ are integrable, and both functions belong to $L^p(\mathbb R)$ for every $x\in\mathbb R$. On the unit interval, the heat modes are the Neumann cosines $\cos(n\pi x)$ with eigenvalues $\lambda_n=(n\pi)^2$. Writing $H_ta$ for the cosine heat series with real coefficients $(a_n)_{n\geq0}$, the collection defines its differentiated series and identifies it with the spatial derivative under the stated summability conditions.
--   $$
--    (H_ta)'(x)=\sum_{n\geq0} e^{-t\lambda_n}\bigl(-n\pi\sin(n\pi x)\bigr)a_n.
--   $$
--   The differentiation criteria apply at every real $x$. For fixed real $t$, one criterion requires a summable sequence $(u_n)$ bounding the absolute differentiated summands for every $n$ and every real spatial argument, together with summability of the undifferentiated series at one real point. The other requires $t>0$, summability of the nonzero reciprocal spectrum, and $\sum_n a_n^2<\infty$. Auxiliary facts give the derivatives of individual cosines and of their heat-weighted terms with or without a fixed coefficient. The squared derivative weight is at most $\lambda_n e^{-2t\lambda_n}$ for every real $t$ and $x$. At positive time this multiplier is at most $t^{-2}\lambda_n^{-1}$ for $n\ne0$, with a zero majorant at $n=0$, so the multiplier sequence is summable when the reciprocal spectrum is summable. Products of real square-summable sequences are absolutely summable and hence summable. The collection also defines the pointwise kernel-derivative constant used for the whole-line $L^1\to L^\infty$ gradient bound.
--
--   The Gaussian facts give finite-exponent integrability for convolution kernels. The differentiation criteria identify the derivative of the Neumann heat series with the series of differentiated modes, which is the quantity used in interval gradient estimates.
-- source:
--   Chemotaxis/PDE/Interval/HeatKernelLpEstimates.lean, lines 23-893, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b7.hex_59.Def_Chemotaxis_PDE_Interval_CosineSpectrum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
/-- Closed-form expression for the finite `L^p` norm of the heat kernel on `ℝ`. -/
def heatKernelLpNormClosedForm (t p : ℝ) : ℝ :=
  (((1 / Real.sqrt (4 * Real.pi * t)) ^ p) *
      Real.sqrt (Real.pi / (p / (4 * t)))) ^ (1 / p)
lemma heatKernel_norm_rpow_integrable {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    MeasureTheory.Integrable (fun x : ℝ => ‖heatKernel t x‖ ^ p) := by
  have hcoeff_nonneg : 0 ≤ 1 / Real.sqrt (4 * Real.pi * t) := by
    positivity
  have hb : 0 < p / (4 * t) := by
    positivity
  unfold heatKernel
  rw [show
      (fun x : ℝ =>
          ‖1 / Real.sqrt (4 * Real.pi * t) *
              Real.exp (-x ^ 2 / (4 * t))‖ ^ p) =
        fun x : ℝ =>
          (1 / Real.sqrt (4 * Real.pi * t)) ^ p *
            Real.exp (-(p / (4 * t)) * x ^ 2) by
      ext x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nonneg,
        abs_of_nonneg (Real.exp_nonneg _)]
      rw [Real.mul_rpow hcoeff_nonneg (Real.exp_nonneg _)]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp [ne_of_gt ht]]
  exact (integrable_exp_neg_mul_sq hb).const_mul _
/-- The heat kernel belongs to every finite `L^p`, `0 < p < ∞`. -/
lemma heatKernel_memLp {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    MeasureTheory.MemLp (fun x : ℝ => heatKernel t x)
      (ENNReal.ofReal p) MeasureTheory.volume := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hp
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := by
    simp
  have hpow :
      MeasureTheory.Integrable
        (fun x : ℝ => ‖heatKernel t x‖ ^ (ENNReal.ofReal p).toReal) := by
    simpa [ENNReal.toReal_ofReal (le_of_lt hp)] using
      heatKernel_norm_rpow_integrable ht hp
  exact (MeasureTheory.integrable_norm_rpow_iff
    (heatKernel_integrable ht).aestronglyMeasurable hp_ne_zero hp_ne_top).mp hpow
lemma heatKernel_translated_norm_rpow_integrable {t p : ℝ} (ht : 0 < t)
    (hp : 0 < p) (x : ℝ) :
    MeasureTheory.Integrable (fun y : ℝ => ‖heatKernel t (x - y)‖ ^ p) := by
  have hkey :
      (fun y : ℝ => ‖heatKernel t (x - y)‖ ^ p) =
        fun y : ℝ => (fun z : ℝ => ‖heatKernel t z‖ ^ p) (y + (-x)) := by
    ext y
    rw [show x - y = -(y + (-x)) by ring, heatKernel_neg]
  rw [hkey]
  exact (heatKernel_norm_rpow_integrable ht hp).comp_add_right (-x)
lemma heatKernel_translated_memLp {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    (x : ℝ) :
    MeasureTheory.MemLp (fun y : ℝ => heatKernel t (x - y))
      (ENNReal.ofReal p) MeasureTheory.volume := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hp
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := by
    simp
  have hpow :
      MeasureTheory.Integrable
        (fun y : ℝ => ‖heatKernel t (x - y)‖ ^ (ENNReal.ofReal p).toReal) := by
    simpa [ENNReal.toReal_ofReal (le_of_lt hp)] using
      heatKernel_translated_norm_rpow_integrable ht hp x
  exact (MeasureTheory.integrable_norm_rpow_iff
    (heatKernel_translated_integrable ht x).aestronglyMeasurable
      hp_ne_zero hp_ne_top).mp hpow
end
end Chemotaxis.PDE
end

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
open Chemotaxis.IntervalDomain
/-- The `unitIntervalCosineMode` used by the heat semigroup is the same
cosine mode as the spectral API in `CosineSpectrum`. -/
theorem unitIntervalCosineMode_eq_cosineMode (n : ℕ) (x : ℝ) :
    unitIntervalCosineMode n x =
      Chemotaxis.CosineSpectrum.cosineMode n x := by
  rfl
/-- Derivative of the unit-interval cosine mode, imported from the spectral API. -/
theorem unitIntervalCosineMode_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (unitIntervalCosineMode n)
      (-((n : ℝ) * Real.pi) *
        Real.sin ((n : ℝ) * Real.pi * x)) x := by
  have hsimpa := Chemotaxis.CosineSpectrum.cosineMode_hasDerivAt n x
  exact hsimpa
/-- Pointwise coefficient multiplying the `n`-th cosine coefficient in the
spatial derivative of the interval heat flow. -/
def unitIntervalCosineHeatGradientPointWeight (t x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-t * unitIntervalCosineEigenvalue n) *
    (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))
/-- Cosine-coefficient model for the spatial derivative of the interval heat
semigroup value at `x`. -/
def unitIntervalCosineHeatGradientValue (t : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, unitIntervalCosineHeatGradientPointWeight t x n * a n
/-- Derivative of a single heat-weighted cosine mode. -/
theorem unitIntervalCosineHeatPointWeight_hasDerivAt
    (t : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => unitIntervalCosineHeatPointWeight t y n)
      (unitIntervalCosineHeatGradientPointWeight t x n) x := by
  have hmode := unitIntervalCosineMode_hasDerivAt n x
  simpa [unitIntervalCosineHeatPointWeight,
    unitIntervalCosineHeatGradientPointWeight, mul_assoc] using
    hmode.const_mul (Real.exp (-t * unitIntervalCosineEigenvalue n))
/-- Derivative of one heat-weighted cosine term with a fixed coefficient. -/
theorem unitIntervalCosineHeatTerm_hasDerivAt
    (t : ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => unitIntervalCosineHeatPointWeight t y n * a n)
      (unitIntervalCosineHeatGradientPointWeight t x n * a n) x := by
  simpa [mul_assoc] using
    (unitIntervalCosineHeatPointWeight_hasDerivAt t n x).mul_const (a n)
/-- Term-by-term differentiation of the cosine heat series, stated with an
explicit summable majorant for the derivative series.  This is the analytic
bridge needed before turning the spectral gradient estimate into an interval
`LpSeminorm` estimate. -/
theorem unitIntervalCosineHeatValue_hasDerivAt_of_summable_bound
    {t x x₀ : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ}
    (hu : Summable u)
    (hbound :
      ∀ n y,
        ‖unitIntervalCosineHeatGradientPointWeight t y n * a n‖ ≤ u n)
    (h₀ :
      Summable fun n => unitIntervalCosineHeatPointWeight t x₀ n * a n) :
    HasDerivAt (fun z : ℝ => unitIntervalCosineHeatValue t a z)
      (unitIntervalCosineHeatGradientValue t a x) x := by
  simpa [unitIntervalCosineHeatValue, unitIntervalCosineHeatGradientValue] using
    (hasDerivAt_tsum
      (𝕜 := ℝ) (F := ℝ)
      (u := u)
      (g := fun n z =>
        unitIntervalCosineHeatPointWeight t z n * a n)
      (g' := fun n z =>
        unitIntervalCosineHeatGradientPointWeight t z n * a n)
      hu
      (fun n y => by
        simpa using unitIntervalCosineHeatTerm_hasDerivAt t a n y)
      (fun n y => by
        simpa using hbound n y)
      (by simpa using h₀)
      x)
/-- Derivative form of `unitIntervalCosineHeatValue_hasDerivAt_of_summable_bound`. -/
theorem unitIntervalCosineHeatValue_deriv_of_summable_bound
    {t x x₀ : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ}
    (hu : Summable u)
    (hbound :
      ∀ n y,
        ‖unitIntervalCosineHeatGradientPointWeight t y n * a n‖ ≤ u n)
    (h₀ :
      Summable fun n => unitIntervalCosineHeatPointWeight t x₀ n * a n) :
    deriv (fun z : ℝ => unitIntervalCosineHeatValue t a z) x =
      unitIntervalCosineHeatGradientValue t a x :=
  (unitIntervalCosineHeatValue_hasDerivAt_of_summable_bound
    (t := t) (x := x) (x₀ := x₀) hu hbound h₀).deriv
/-- The squared pointwise derivative weight is bounded by the spectral
gradient multiplier. -/
lemma unitIntervalCosineHeatGradientPointWeight_sq_le_multiplier
    (t x : ℝ) (n : ℕ) :
    (unitIntervalCosineHeatGradientPointWeight t x n) ^ 2 ≤
      unitIntervalCosineHeatGradientMultiplier t n := by
  let lambda := unitIntervalCosineEigenvalue n
  let s := Real.sin ((n : ℝ) * Real.pi * x)
  have hsin : s ^ 2 ≤ 1 := by
    dsimp [s]
    rw [sq_le_one_iff_abs_le_one]
    exact abs_sin_le_one _
  have hcoeff_nonneg : 0 ≤ (Real.exp (-t * lambda)) ^ 2 * lambda := by
    dsimp [lambda, unitIntervalCosineEigenvalue]
    positivity
  calc
    (unitIntervalCosineHeatGradientPointWeight t x n) ^ 2
        = (Real.exp (-t * lambda)) ^ 2 * lambda * s ^ 2 := by
          dsimp [unitIntervalCosineHeatGradientPointWeight, lambda,
            unitIntervalCosineEigenvalue, s]
          ring
    _ ≤ (Real.exp (-t * lambda)) ^ 2 * lambda * 1 := by
          exact mul_le_mul_of_nonneg_left hsin hcoeff_nonneg
    _ = unitIntervalCosineHeatGradientMultiplier t n := by
          dsimp [unitIntervalCosineHeatGradientMultiplier, lambda]
          rw [mul_one, sq, ← Real.exp_add]
          ring_nf
/-- The nonzero spectral multiplier is controlled by the reciprocal spectrum. -/
lemma unitIntervalCosineHeatGradientMultiplier_le_reciprocal
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≠ 0) :
    unitIntervalCosineHeatGradientMultiplier t n ≤
      (1 / t ^ 2) * (1 / unitIntervalCosineEigenvalue n) := by
  let lambda := unitIntervalCosineEigenvalue n
  have hnpos_real : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hlambda_pos : 0 < lambda := by
    dsimp [lambda, unitIntervalCosineEigenvalue]
    exact sq_pos_of_pos (mul_pos hnpos_real Real.pi_pos)
  let z := (t * lambda) * Real.exp (-(t * lambda))
  have hz_nonneg : 0 ≤ z := by
    dsimp [z]
    positivity
  have hz_le_one : z ≤ 1 := by
    dsimp [z]
    exact real_mul_exp_neg_le_one (by positivity)
  have hz_sq : z ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    rw [abs_of_nonneg hz_nonneg]
    exact hz_le_one
  have hscale_nonneg : 0 ≤ 1 / (t ^ 2 * lambda) := by
    positivity
  calc
    unitIntervalCosineHeatGradientMultiplier t n
        = (1 / (t ^ 2 * lambda)) * z ^ 2 := by
          dsimp [unitIntervalCosineHeatGradientMultiplier, z, lambda]
          have hexp_sq :
              (Real.exp (-(t * unitIntervalCosineEigenvalue n))) ^ 2 =
                Real.exp (-2 * t * unitIntervalCosineEigenvalue n) := by
            rw [sq, ← Real.exp_add]
            congr 1
            ring
          rw [show
              (t * unitIntervalCosineEigenvalue n *
                  Real.exp (-(t * unitIntervalCosineEigenvalue n))) ^ 2 =
                t ^ 2 * (unitIntervalCosineEigenvalue n) ^ 2 *
                  Real.exp (-2 * t * unitIntervalCosineEigenvalue n) by
            rw [mul_pow, mul_pow, hexp_sq]]
          field_simp [ne_of_gt ht, ne_of_gt hlambda_pos]
    _ ≤ (1 / (t ^ 2 * lambda)) * 1 := by
          exact mul_le_mul_of_nonneg_left hz_sq hscale_nonneg
    _ = (1 / t ^ 2) * (1 / unitIntervalCosineEigenvalue n) := by
          dsimp [lambda]
          field_simp [ne_of_gt ht, ne_of_gt hlambda_pos]
/-- A summable majorant for the heat-gradient trace. -/
def unitIntervalCosineHeatGradientTraceMajorant (t : ℝ) (n : ℕ) : ℝ :=
  (1 / t ^ 2) * unitIntervalCosineReciprocalEigenvalueTerm n
/-- Each heat-gradient trace summand is controlled by the reciprocal-spectrum
majorant. -/
lemma unitIntervalCosineHeatGradientMultiplier_le_majorant
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    unitIntervalCosineHeatGradientMultiplier t n ≤
      unitIntervalCosineHeatGradientTraceMajorant t n := by
  by_cases hn : n = 0
  · subst n
    simp [unitIntervalCosineHeatGradientTraceMajorant,
      unitIntervalCosineHeatGradientMultiplier,
      unitIntervalCosineReciprocalEigenvalueTerm, unitIntervalCosineEigenvalue]
  · have hrecip :=
      unitIntervalCosineHeatGradientMultiplier_le_reciprocal
        (t := t) ht (n := n) hn
    simpa [unitIntervalCosineHeatGradientTraceMajorant,
      unitIntervalCosineReciprocalEigenvalueTerm, hn] using hrecip
/-- The heat-gradient trace is summable when the nonzero reciprocal spectrum
is summable. -/
lemma unitIntervalCosineHeatGradientTrace_summable
    {t : ℝ} (ht : 0 < t)
    (hrecip : Summable unitIntervalCosineReciprocalEigenvalueTerm) :
    Summable fun n => unitIntervalCosineHeatGradientMultiplier t n := by
  have hnonneg :
      ∀ n, 0 ≤ unitIntervalCosineHeatGradientMultiplier t n := by
    intro n
    dsimp [unitIntervalCosineHeatGradientMultiplier,
      unitIntervalCosineEigenvalue]
    positivity
  have hdom :
      ∀ n,
        unitIntervalCosineHeatGradientMultiplier t n ≤
          unitIntervalCosineHeatGradientTraceMajorant t n :=
    unitIntervalCosineHeatGradientMultiplier_le_majorant ht
  exact Summable.of_nonneg_of_le hnonneg hdom
    (by
      refine (hrecip.mul_left (1 / t ^ 2)).congr (fun n => ?_)
      simp [unitIntervalCosineHeatGradientTraceMajorant])
/-- Absolute summability of products from square summability, the summability
part of the real Cauchy-Schwarz estimate. -/
lemma real_summable_abs_mul_of_summable_sq
    {u v : ℕ → ℝ} (hu : Summable fun n => (u n) ^ 2)
    (hv : Summable fun n => (v n) ^ 2) :
    Summable fun n => |u n * v n| := by
  have hdom :
      ∀ n, |u n * v n| ≤
        (1 / 2) * (u n) ^ 2 + (1 / 2) * (v n) ^ 2 := by
    intro n
    rw [abs_mul]
    have hsq := sq_nonneg (|u n| - |v n|)
    nlinarith [sq_abs (u n), sq_abs (v n), hsq]
  exact Summable.of_nonneg_of_le (fun n => abs_nonneg _)
    hdom ((hu.mul_left (1 / 2)).add (hv.mul_left (1 / 2)))
/-- Summability of products from square summability. -/
lemma real_summable_mul_of_summable_sq
    {u v : ℕ → ℝ} (hu : Summable fun n => (u n) ^ 2)
    (hv : Summable fun n => (v n) ^ 2) :
    Summable fun n => u n * v n :=
  Summable.of_abs (real_summable_abs_mul_of_summable_sq hu hv)
/-- Term-by-term differentiation of the cosine heat series for `L²`
coefficient data.  The derivative majorant is discharged from the
heat-gradient trace and the coefficient `L²` norm. -/
theorem unitIntervalCosineHeatValue_hasDerivAt_of_l2
    {t x : ℝ} (ht : 0 < t)
    (hrecip : Summable unitIntervalCosineReciprocalEigenvalueTerm)
    {a : ℕ → ℝ} (ha : Summable fun n => (a n) ^ 2) :
    HasDerivAt (fun z : ℝ => unitIntervalCosineHeatValue t a z)
      (unitIntervalCosineHeatGradientValue t a x) x := by
  let m : ℕ → ℝ := fun n => unitIntervalCosineHeatGradientMultiplier t n
  let u : ℕ → ℝ := fun n => Real.sqrt (m n) * |a n|
  have hm_nonneg : ∀ n, 0 ≤ m n := by
    intro n
    dsimp [m, unitIntervalCosineHeatGradientMultiplier,
      unitIntervalCosineEigenvalue]
    positivity
  have hm : Summable m := by
    simpa [m] using unitIntervalCosineHeatGradientTrace_summable ht hrecip
  have hsqrt_sq : Summable fun n => (Real.sqrt (m n)) ^ 2 := by
    refine hm.congr ?_
    intro n
    exact (Real.sq_sqrt (hm_nonneg n)).symm
  have hu_abs :
      Summable fun n => |Real.sqrt (m n) * a n| :=
    real_summable_abs_mul_of_summable_sq hsqrt_sq ha
  have hu : Summable u := by
    simpa [u, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hu_abs
  have hbound :
      ∀ n y,
        ‖unitIntervalCosineHeatGradientPointWeight t y n * a n‖ ≤ u n := by
    intro n y
    have hsq :=
      unitIntervalCosineHeatGradientPointWeight_sq_le_multiplier t y n
    have hw_abs :
        |unitIntervalCosineHeatGradientPointWeight t y n| ≤
          Real.sqrt (m n) := by
      simpa [m] using Real.abs_le_sqrt hsq
    calc
      ‖unitIntervalCosineHeatGradientPointWeight t y n * a n‖
          = |unitIntervalCosineHeatGradientPointWeight t y n| * |a n| := by
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ Real.sqrt (m n) * |a n| :=
            mul_le_mul_of_nonneg_right hw_abs (abs_nonneg _)
      _ = u n := rfl
  have htrace :=
    unitIntervalCosineHeatTrace_summable ht hrecip
  have hpoint₀ :
      Summable fun n => (unitIntervalCosineHeatPointWeight t 0 n) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _)
      (fun n => unitIntervalCosineHeatPointWeight_sq_le_traceTerm t 0 n)
      htrace
  have h₀ :
      Summable fun n => unitIntervalCosineHeatPointWeight t 0 n * a n :=
    real_summable_mul_of_summable_sq hpoint₀ ha
  exact unitIntervalCosineHeatValue_hasDerivAt_of_summable_bound
    (t := t) (x := x) (x₀ := 0) hu hbound h₀
/-- Derivative identity for the cosine heat series with `L²` coefficient data. -/
theorem unitIntervalCosineHeatValue_deriv_of_l2
    {t x : ℝ} (ht : 0 < t)
    (hrecip : Summable unitIntervalCosineReciprocalEigenvalueTerm)
    {a : ℕ → ℝ} (ha : Summable fun n => (a n) ^ 2) :
    deriv (fun z : ℝ => unitIntervalCosineHeatValue t a z) x =
      unitIntervalCosineHeatGradientValue t a x :=
  (unitIntervalCosineHeatValue_hasDerivAt_of_l2
    (t := t) (x := x) ht hrecip ha).deriv
/-- Pointwise kernel-derivative constant for the `L¹ → L∞` gradient estimate. -/
def heatSemigroupGradientL1LinftyConstant (t : ℝ) : ℝ :=
  ((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
    (Real.sqrt (1 / (4 * t)))⁻¹
end
end Chemotaxis.PDE
end


