-- Prove2me | Definitions.hex_d8.hex_cd.Def_Chemotaxis_PDE_Interval_IntervalSourceCoefficientTimeC1
-- name    : Chemotaxis_PDE_Interval_IntervalSourceCoefficientTimeC1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:47.693201+00:00
-- url     : https://prove2.me/theorems/d8cd1a19-b1a7-51c9-8111-9ac562af98a2
-- title:
--   Time regularity of Neumann cosine heat series
-- statement:
--   For the Neumann Laplacian on $[0,1]$, write $\lambda_n=(n\pi)^2$ and use the cosine modes $\cos(n\pi x)$ for $n\ge0$. Suppose the real source coefficients $a_n$ are continuously differentiable on $\mathbb R$, their absolute values are bounded by a summable sequence $E_n$, and their time derivatives have a common absolute bound $D\ge0$. Given real initial coefficients $\alpha_n$, define the Duhamel coefficients $b_n$ and the restarted coefficients $c_n$ by
--   $$
--   b_n(t)=\int_0^t e^{-(t-s)\lambda_n}a_n(s)\,ds,\qquad c_n(t)=e^{-t\lambda_n}\alpha_n+b_n(t).
--   $$
--   For every $n$ and every real $t$, the coefficient $b_n$ has the continuous derivative
--   $$
--   b_n'(t)=a_n(t)-\lambda_n b_n(t)=e^{-t\lambda_n}a_n(0)+\int_0^t e^{-(t-s)\lambda_n}a_n'(s)\,ds.
--   $$
--   For every $t\ge0$, the exponential term is bounded in absolute value by $E_n$ for every $n$, and the integral term is bounded in absolute value by $D/n^2$ for $n\ge1$. In the zero mode, $b_0'(t)=a_0(t)$, so $|b_0'(t)|\le E_0$. These bounds give a summable majorant independent of $t\ge0$, and the derivative coefficients are absolutely summable at every $t>0$. An auxiliary summability fact is $\sum_{n\ge0}\lambda_n e^{-\tau\lambda_n}<\infty$ for every $\tau>0$.
--
--   For every fixed $x\in\mathbb R$ and every $t_0>0$, the Duhamel cosine series has the time derivative given by the cosine series with coefficients $a_n(t_0)-\lambda_n b_n(t_0)$. If $|\alpha_n|\le M$ for every $n$ for some $M\ge0$, the homogeneous series with coefficients $e^{-t\lambda_n}\alpha_n$ has the time derivative given by the coefficients $-\lambda_n e^{-t_0\lambda_n}\alpha_n$. Under both sets of hypotheses, the restarted series has the time derivative given by the coefficients $a_n(t_0)-\lambda_n c_n(t_0)$. The Duhamel, homogeneous, and restarted series are each jointly continuous on $(0,\infty)\times\mathbb R$ under their respective hypotheses.
--
--   These results identify the source and Laplacian contributions mode by mode in the time derivative of the restarted heat evolution and give positive-time joint continuity of its value.
-- source:
--   Chemotaxis/PDE/Interval/IntervalSourceCoefficientTimeC1.lean, lines 66-908, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_85.hex_a5.Def_Chemotaxis_PDE_Interval_IntervalDuhamelClosedC2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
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
open scoped Topology
namespace Chemotaxis.IntervalSourceCoefficientTimeC1
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalDuhamelClosedC2 (duhamelSpectralCoeff duhamelSpectralCoeff_eigenvalue_summable)
/-- **Spectral Duhamel ODE.**  If the source coefficient `s ↦ a s n` is
continuous (implied by `DuhamelSourceTimeC1`), then the spectral Duhamel
coefficient `bₙ(t) = ∫₀ᵗ e^{−(t−s)λₙ} aₙ(s) ds` satisfies
`d/dt bₙ(t) = aₙ(t) − λₙ · bₙ(t)`.

Proof: factor `bₙ(t) = e^{−tλ} · ∫₀ᵗ e^{sλ} aₙ(s) ds`, then apply the
product rule and FTC. -/
theorem duhamelSpectralCoeff_hasDerivAt
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    (t : ℝ) (n : ℕ) :
    HasDerivAt (fun r => duhamelSpectralCoeff a r n)
      (a t n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a t n) t := by
  set lam := unitIntervalCosineEigenvalue n
  have hcont_an : Continuous (fun s => a s n) :=
    continuous_iff_continuousAt.2 (fun s => (src.hderiv s n).continuousAt)
  -- Factor: b(r) = e^{-rλ} · G(r) where G(r) = ∫₀ʳ e^{sλ} a(s,n) ds.
  set G : ℝ → ℝ := fun r =>
    ∫ s in (0 : ℝ)..r, Real.exp (s * lam) * a s n
  have hfactor : ∀ r, duhamelSpectralCoeff a r n =
      Real.exp (-r * lam) * G r := by
    intro r; change (∫ s in (0:ℝ)..r, _) = _
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun s _ => by
      rw [show -(r - s) * lam = -r * lam + s * lam from by ring,
        Real.exp_add, mul_assoc])
  -- HasDerivAt of e^{-rλ} at r = t.
  have hd_exp : HasDerivAt (fun r => Real.exp (-r * lam))
      (-lam * Real.exp (-t * lam)) t := by
    have h1 : HasDerivAt (fun r : ℝ => -r * lam) (-1 * lam) t := by
      exact (hasDerivAt_id t).neg.mul_const lam
    have h2 := h1.exp
    simp only [neg_mul, one_mul] at h2 ⊢
    convert h2 using 1; ring
  -- HasDerivAt of G at r = t (FTC).
  have hG_cont : Continuous (fun s => Real.exp (s * lam) * a s n) := by
    exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      hcont_an
  have hd_G : HasDerivAt G (Real.exp (t * lam) * a t n) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hG_cont.intervalIntegrable 0 t)
      hG_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hG_cont.continuousAt
  -- Product rule + simplification: e^{-tλ} * e^{tλ} = 1.
  have hexp_cancel : Real.exp (-t * lam) * Real.exp (t * lam) = 1 := by
    rw [← Real.exp_add, show -t * lam + t * lam = 0 from by ring,
      Real.exp_zero]
  have hderiv_val :
      -lam * Real.exp (-t * lam) * G t +
        Real.exp (-t * lam) * (Real.exp (t * lam) * a t n) =
      a t n - lam * (Real.exp (-t * lam) * G t) := by
    rw [← mul_assoc (Real.exp _), hexp_cancel, one_mul]; ring
  have hprod : HasDerivAt (fun r => Real.exp (-r * lam) * G r)
      (a t n - lam * (Real.exp (-t * lam) * G t)) t :=
    (hd_exp.mul hd_G).congr_deriv hderiv_val
  -- Rewrite to duhamelSpectralCoeff form.
  rw [show (fun r => duhamelSpectralCoeff a r n) =
      (fun r => Real.exp (-r * lam) * G r) from funext hfactor,
    hfactor t]
  exact hprod
/-- **Continuity of the spectral Duhamel derivative.**  The derivative
`t ↦ a(t,n) − λₙ · bₙ(t)` is continuous in `t`.  This follows from
continuity of the source coefficient (from `DuhamelSourceTimeC1`) and
continuity of `bₙ` (itself continuous as an integral of a continuous
integrand with moving upper limit). -/
theorem duhamelSpectralCoeff_deriv_continuous
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) (n : ℕ) :
    Continuous (fun t =>
      a t n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a t n) := by
  have hcont_an : Continuous (fun s => a s n) :=
    continuous_iff_continuousAt.2
      (fun s => (src.hderiv s n).continuousAt)
  have hcont_b : Continuous (fun t => duhamelSpectralCoeff a t n) :=
    continuous_iff_continuousAt.2
      (fun t => (duhamelSpectralCoeff_hasDerivAt src t n).continuousAt)
  exact hcont_an.sub (continuous_const.mul hcont_b)
/-- **Summability of spectral Duhamel derivative coefficients.**
`∑ₙ |a(t,n) − λₙ bₙ(t)| < ∞` for `t > 0`, from the ℓ¹ envelope of
`DuhamelSourceTimeC1` and the eigenvalue-weighted summability of the
Duhamel coefficients. -/
theorem duhamelSpectralCoeff_deriv_abs_summable
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) {t : ℝ} (ht : 0 < t) :
    Summable (fun n => |a t n - unitIntervalCosineEigenvalue n *
      duhamelSpectralCoeff a t n|) := by
  have heig := duhamelSpectralCoeff_eigenvalue_summable src ht
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _)
    (fun n => ?_) (src.henv_summable.add heig)
  have henv : |a t n| ≤ src.envelope n := src.henv_bound t ht.le n
  have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
    unfold unitIntervalCosineEigenvalue; positivity
  calc |a t n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a t n|
      ≤ |a t n| + |unitIntervalCosineEigenvalue n *
          duhamelSpectralCoeff a t n| := by
        calc |a t n - _| = |a t n + (-_)| := by rw [sub_eq_add_neg]
          _ ≤ |a t n| + |-_| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
    _ ≤ src.envelope n + unitIntervalCosineEigenvalue n *
          |duhamelSpectralCoeff a t n| := by
        rw [abs_mul, abs_of_nonneg hlam_nn]
        linarith
/-- **IBP simplification: the spectral derivative equals exponential + integral.**
From `duhamelCoeff_eigenvalue_mul`, the derivative `a(t,n) − λₙ bₙ(t)` equals
`e^{−tλₙ} a(0,n) + ∫₀ᵗ e^{−(t−s)λₙ} adot(s,n) ds`. -/
theorem duhamelSpectralCoeff_deriv_eq_ibp
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    (t : ℝ) (n : ℕ) :
    a t n - unitIntervalCosineEigenvalue n *
      duhamelSpectralCoeff a t n =
    Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n +
      ∫ s in (0:ℝ)..t,
        Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) *
          src.adot s n := by
  have hIBP := Chemotaxis.IntervalDuhamelClosedC2.duhamelCoeff_eigenvalue_mul
    (lam := unitIntervalCosineEigenvalue n)
    (fun s => src.hderiv s n) (src.hadotcont n) (t := t)
  simp only [duhamelSpectralCoeff] at hIBP ⊢
  linarith
/-- **Uniform bound on the exponential piece.**  `|e^{−tλ} a(0,n)| ≤ envelope(n)`
for `t ≥ 0`, `λ ≥ 0`, from `e^{−tλ} ≤ 1` and `|a(0,n)| ≤ envelope(n)`. -/
theorem duhamelSpectralCoeff_exp_piece_bound
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n| ≤
      src.envelope n := by
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hlam_nn : 0 ≤ unitIntervalCosineEigenvalue n := by
    unfold unitIntervalCosineEigenvalue; positivity
  have henv_nn : 0 ≤ src.envelope n :=
    le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl n)
  calc Real.exp (-t * unitIntervalCosineEigenvalue n) * |a 0 n|
      ≤ 1 * src.envelope n := by
        apply mul_le_mul _ (src.henv_bound 0 le_rfl n)
          (abs_nonneg _) (by linarith)
        exact Real.exp_le_one_iff.2 (by nlinarith)
    _ = src.envelope n := one_mul _
/-- **Parabolic gain bound on the integral piece.**  For `t ≥ 0`,
`|∫₀ᵗ e^{−(t−s)λ} adot(s,n) ds| ≤ |derivBound| · (1/n²)`.

Uses `|adot| ≤ derivBound` and the parabolic gain `λ ∫₀ᵗ e^{-(t-s)λ} ≤ 1`,
giving `∫₀ᵗ e^{-(t-s)λ} ≤ 1/λ_n = 1/(nπ)² ≤ 1/n²` for `n ≥ 1`.
For `n = 0` (λ₀ = 0): the integrand is `adot(s,0)`, but
`reciprocalSquareTerm 0 = 1/0 = 0`, and the integral is bounded by
`derivBound · t`, so we need a different bound. We use the fact that for
`λ = 0`, the integral `∫₀ᵗ adot = ∑ coefficient differences` is bounded
by `2 · envelope(0)` from the IBP identity (since the derivative series
telescopes). -/
theorem duhamelSpectralCoeff_integral_piece_bound
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |∫ s in (0:ℝ)..t,
        Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) *
          src.adot s n| ≤
      src.derivBound *
        ∫ s in (0:ℝ)..t,
          Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
  have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
    unfold unitIntervalCosineEigenvalue; positivity
  have hdb_nn : 0 ≤ src.derivBound :=
    le_trans (abs_nonneg _) (src.hderivBound 0 le_rfl 0)
  calc |∫ s in (0:ℝ)..t, Real.exp (-(t - s) *
        unitIntervalCosineEigenvalue n) * src.adot s n|
      ≤ ∫ s in (0:ℝ)..t, |Real.exp (-(t - s) *
          unitIntervalCosineEigenvalue n) * src.adot s n| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ s in (0:ℝ)..t, src.derivBound *
          Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
        apply intervalIntegral.integral_mono_on ht
        · apply ContinuousOn.intervalIntegrable
          exact ((Real.continuous_exp.comp (by fun_prop :
            Continuous (fun s => -(t - s) * unitIntervalCosineEigenvalue n))).mul
            (src.hadotcont n)).continuousOn.abs
        · apply ContinuousOn.intervalIntegrable
          exact (continuous_const.mul (Real.continuous_exp.comp
            (by fun_prop : Continuous (fun s =>
              -(t - s) * unitIntervalCosineEigenvalue n)))).continuousOn
        · intro s hs
          rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (src.hderivBound s (by linarith [hs.1]) n) (Real.exp_nonneg _)
    _ = src.derivBound * ∫ s in (0:ℝ)..t,
          Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
        rw [← intervalIntegral.integral_const_mul]
open Chemotaxis.IntervalDomainRegularityBootstrap (reciprocalSquareTerm reciprocalSquareTerm_summable) in
/-- **Summable uniform-in-time bound on the spectral derivative.**
For all `t ≥ 0` and all `n`,
`|a(t,n) − λₙ bₙ(t)| ≤ envelope(n) + derivBound · (1/n²)`.

For `n = 0` (λ₀ = 0): the derivative is just `a(t,0)` bounded by
`envelope(0)`; `reciprocalSquareTerm 0 = 0` so the bound is tight.
For `n ≥ 1`: the IBP decomposition + `parabolicGain_le_one` gives
`|integral piece| ≤ derivBound / λₙ ≤ derivBound / n²`. -/
theorem duhamelSpectralCoeff_deriv_summable_uniform_bound
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |a t n - unitIntervalCosineEigenvalue n *
      duhamelSpectralCoeff a t n| ≤
      src.envelope n + src.derivBound * reciprocalSquareTerm n := by
  have hdb_nn : 0 ≤ src.derivBound :=
    le_trans (abs_nonneg _) (src.hderivBound 0 le_rfl 0)
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · -- n = 0: λ₀ = 0, so the derivative is just a(t,0).
    subst hn0
    have : unitIntervalCosineEigenvalue 0 = 0 := by
      simp [unitIntervalCosineEigenvalue]
    have : reciprocalSquareTerm 0 = 0 := by
      simp [reciprocalSquareTerm]
    simp only [this, mul_zero, add_zero, ‹unitIntervalCosineEigenvalue 0 = 0›,
      zero_mul, sub_zero]
    exact src.henv_bound t ht 0
  · -- n ≥ 1: use IBP decomposition + parabolic gain.
    rw [duhamelSpectralCoeff_deriv_eq_ibp src t n]
    have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    have hlam_pos : 0 < unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue
      have : (0 : ℝ) < n := Nat.cast_pos.2 hn
      positivity
    have h1 := duhamelSpectralCoeff_exp_piece_bound src ht n
    have h2 := duhamelSpectralCoeff_integral_piece_bound src ht n
    have hgain := Chemotaxis.IntervalDuhamelRegularity.parabolicGain_le_one
      hlam_nn ht
    -- From parabolic gain: λ · ∫ ≤ 1 and λ > 0 gives ∫ ≤ 1/λ.
    have hint_le_inv : ∫ s in (0:ℝ)..t,
        Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) ≤
        1 / unitIntervalCosineEigenvalue n := by
      rw [le_div_iff₀ hlam_pos]; linarith
    -- 1/λ_n = 1/(nπ)² ≤ 1/n² since π ≥ 1.
    have hinv_le_recip :
        1 / unitIntervalCosineEigenvalue n ≤ reciprocalSquareTerm n := by
      rw [reciprocalSquareTerm, unitIntervalCosineEigenvalue]
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      calc ((n : ℝ) * Real.pi) ^ 2
          = (n : ℝ) ^ 2 * Real.pi ^ 2 := by ring
        _ ≥ (n : ℝ) ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [Real.pi_gt_three]
        _ = (n : ℝ) ^ 2 := mul_one _
    -- Combine: derivBound · ∫ ≤ derivBound · 1/n².
    have hint_bound : src.derivBound *
        ∫ s in (0:ℝ)..t,
          Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) ≤
        src.derivBound * reciprocalSquareTerm n :=
      mul_le_mul_of_nonneg_left (hint_le_inv.trans hinv_le_recip) hdb_nn
    linarith [abs_add_le
      (Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n)
      (∫ s in (0:ℝ)..t,
        Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) *
          src.adot s n)]
open Chemotaxis.CosineSpectrum (cosineMode) in
open Chemotaxis.IntervalDuhamelClosedC2 (cosineCoeff_summable_of_eigenvalue_summable) in
open Chemotaxis.IntervalDomainRegularityBootstrap (reciprocalSquareTerm reciprocalSquareTerm_summable) in
/-- **G4g: Term-by-term time differentiation of the Duhamel cosine series.**

For fixed `x` and any `t₀ > 0`, the cosine series
`t ↦ ∑' n, bₙ(t) · cos(nπx)` has time derivative
`∑' n, (aₙ(t₀) − λₙ bₙ(t₀)) · cos(nπx)`.

Uses `hasDerivAt_tsum_of_isPreconnected` on `(0,∞)` with the summable
uniform bound `envelope(n) + derivBound/n²` from G4f. -/
theorem duhamelSpectralCosineSeries_hasDerivAt_time
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x : ℝ) :
    HasDerivAt
      (fun t => ∑' n, duhamelSpectralCoeff a t n * cosineMode n x)
      (∑' n, (a t₀ n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a t₀ n) * cosineMode n x) t₀ := by
  have hcos_le : ∀ n, |cosineMode n x| ≤ 1 := fun n => by
    simp only [cosineMode]; exact Real.abs_cos_le_one _
  -- Summable uniform bound.
  set u : ℕ → ℝ := fun n =>
    src.envelope n + src.derivBound * reciprocalSquareTerm n
  have henv_nn : ∀ n, 0 ≤ src.envelope n := fun n =>
    le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl n)
  have hdb_nn : 0 ≤ src.derivBound :=
    le_trans (abs_nonneg _) (src.hderivBound 0 le_rfl 0)
  have hu : Summable u := src.henv_summable.add
    (reciprocalSquareTerm_summable.mul_left src.derivBound)
  have hu_nn : ∀ n, 0 ≤ u n := fun n => add_nonneg (henv_nn n)
    (mul_nonneg hdb_nn (by unfold reciprocalSquareTerm; positivity))
  -- Per-mode HasDerivAt.
  have hg : ∀ n (t : ℝ), t ∈ Set.Ioi (0 : ℝ) → HasDerivAt
      (fun t => duhamelSpectralCoeff a t n * cosineMode n x)
      ((a t n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a t n) * cosineMode n x) t :=
    fun n t _ => (duhamelSpectralCoeff_hasDerivAt src t n).mul_const _
  -- Derivative norm bound.
  have hg' : ∀ n (t : ℝ), t ∈ Set.Ioi (0 : ℝ) →
      ‖(a t n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a t n) * cosineMode n x‖ ≤ u n := by
    intro n t ht
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ u n * 1 := mul_le_mul
          (duhamelSpectralCoeff_deriv_summable_uniform_bound src
            (le_of_lt ht) n)
          (hcos_le n) (abs_nonneg _) (hu_nn n)
      _ = u n := mul_one _
  -- Pointwise summability.
  have hg0 : Summable (fun n =>
      duhamelSpectralCoeff a t₀ n * cosineMode n x) := by
    have ⟨_, habs⟩ := cosineCoeff_summable_of_eigenvalue_summable
      (duhamelSpectralCoeff_eigenvalue_summable src ht₀)
    apply Summable.of_norm
    refine habs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hcos_le n)
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi
    isPreconnected_Ioi hg hg' (Set.mem_Ioi.2 ht₀) hg0
    (Set.mem_Ioi.2 ht₀)
/-- `∑ₙ λₙ e^{−τλₙ} < ∞` for `τ > 0`.  Comparison with `n² e^{-cn}`. -/
 theorem eigenvalue_mul_exp_summable {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun n : ℕ =>
      unitIntervalCosineEigenvalue n *
        Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by
  have hc : 0 < τ * Real.pi ^ 2 := by positivity
  have hbase := (Real.summable_pow_mul_exp_neg_nat_mul 2 hc).mul_left
    (Real.pi ^ 2)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by unfold unitIntervalCosineEigenvalue; positivity)
      (Real.exp_nonneg _)) (fun n => ?_) hbase
  simp only [unitIntervalCosineEigenvalue]
  calc ((n : ℝ) * Real.pi) ^ 2 *
        Real.exp (-τ * ((n : ℝ) * Real.pi) ^ 2)
      = (n : ℝ) ^ 2 * Real.pi ^ 2 *
          Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ) ^ 2) := by ring_nf
    _ ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 *
          Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp_of_le
        have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · simp [h]
          · exact le_self_pow₀ (Nat.one_le_cast.2 h) (by norm_num)
        nlinarith
    _ = Real.pi ^ 2 * ((n : ℝ) ^ 2 *
          Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ))) := by ring
open Chemotaxis.CosineSpectrum (cosineMode) in
/-- **G4h: Time derivative of the homogeneous cosine-heat series.**
For bounded `a₀` and `t₀ > 0`, `t ↦ ∑' n, e^{−tλₙ} a₀ₙ cos(nπx)` has
time derivative `∑' n, (−λₙ e^{−t₀λₙ}) a₀ₙ cos(nπx)` at `t₀`. -/
theorem homogeneousCosineSeries_hasDerivAt_time
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x : ℝ) :
    HasDerivAt
      (fun t => ∑' n, Real.exp (-t * unitIntervalCosineEigenvalue n) *
        a₀ n * cosineMode n x)
      (∑' n, -(unitIntervalCosineEigenvalue n *
        Real.exp (-t₀ * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x) t₀ := by
  have hcos_le : ∀ n, |cosineMode n x| ≤ 1 := fun n => by
    simp only [cosineMode]; exact Real.abs_cos_le_one _
  have ht₀2 : 0 < t₀ / 2 := by linarith
  set u : ℕ → ℝ := fun n =>
    unitIntervalCosineEigenvalue n *
      Real.exp (-(t₀ / 2) * unitIntervalCosineEigenvalue n) * M
  have hu : Summable u := (eigenvalue_mul_exp_summable ht₀2).mul_right _
  have hu_nn : ∀ n, 0 ≤ u n := fun n =>
    mul_nonneg (mul_nonneg (by unfold unitIntervalCosineEigenvalue; positivity)
      (Real.exp_nonneg _)) hM
  -- Per-mode HasDerivAt.
  have hg : ∀ n (t : ℝ), t ∈ Set.Ioi (t₀ / 2) → HasDerivAt
      (fun t => Real.exp (-t * unitIntervalCosineEigenvalue n) *
        a₀ n * cosineMode n x)
      (-(unitIntervalCosineEigenvalue n *
        Real.exp (-t * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x) t := by
    intro n t _
    set lam := unitIntervalCosineEigenvalue n
    rw [show (fun t => Real.exp (-t * lam) * a₀ n * cosineMode n x) =
        (fun t => Real.exp (-t * lam) * (a₀ n * cosineMode n x))
        from funext (fun _ => by ring)]
    have harg : HasDerivAt (fun r : ℝ => -r * lam) (-lam) t := by
      simpa using (hasDerivAt_id t).neg.mul_const lam
    exact (harg.exp.mul_const _).congr_deriv (by ring)
  -- Derivative bound on (t₀/2, ∞).
  have hg' : ∀ n (t : ℝ), t ∈ Set.Ioi (t₀ / 2) →
      ‖-(unitIntervalCosineEigenvalue n *
        Real.exp (-t * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x‖ ≤ u n := by
    intro n t ht
    have ht2 : t₀ / 2 ≤ t := le_of_lt (Set.mem_Ioi.1 ht)
    have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    rw [Real.norm_eq_abs]
    set lam := unitIntervalCosineEigenvalue n
    set e := Real.exp (-t * lam)
    have he_nn : 0 ≤ e := Real.exp_nonneg _
    -- Unfold: |-(lam*e) * a₀ n * cos| = lam * e * |a₀ n| * |cos|
    have habs_eq :
        |-(lam * e) * a₀ n * cosineMode n x| =
          lam * e * |a₀ n| * |cosineMode n x| := by
      rw [show -(lam * e) * a₀ n * cosineMode n x =
          -(lam * e * a₀ n * cosineMode n x) from by ring,
        abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hlam_nn, abs_of_nonneg he_nn]
    rw [habs_eq]
    -- Step 1: lam * e * |a₀ n| * |cos| ≤ lam * e * M (using |a₀ n| ≤ M, |cos| ≤ 1)
    have hstep1 : lam * e * |a₀ n| * |cosineMode n x| ≤ lam * e * M :=
      calc lam * e * |a₀ n| * |cosineMode n x|
          ≤ lam * e * M * 1 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (ha₀ n) (mul_nonneg hlam_nn he_nn))
              (hcos_le n) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hlam_nn he_nn) hM)
        _ = lam * e * M := mul_one _
    -- Step 2: e = exp(-t*lam) ≤ exp(-(t₀/2)*lam) since t ≥ t₀/2
    calc lam * e * |a₀ n| * |cosineMode n x|
        ≤ lam * e * M := hstep1
      _ ≤ lam * Real.exp (-(t₀ / 2) * lam) * M := by
          apply mul_le_mul_of_nonneg_right _ hM
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp_of_le (by nlinarith)) hlam_nn
      _ = u n := rfl
  -- Pointwise summability at t₀.
  -- Majorant: exp(-t₀*lam) * M, summable by unitIntervalCosineHeatTrace_single_exp_summable.
  have hg0 : Summable (fun n =>
      Real.exp (-t₀ * unitIntervalCosineEigenvalue n) *
        a₀ n * cosineMode n x) := by
    refine Summable.of_norm_bounded
      (g := fun n => Real.exp (-t₀ * unitIntervalCosineEigenvalue n) * M)
      ((Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineHeatTrace_single_exp_summable
        ht₀).mul_right M)
      (fun n => ?_)
    rw [Real.norm_eq_abs,
      show Real.exp (-t₀ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x =
        Real.exp (-t₀ * unitIntervalCosineEigenvalue n) *
          (a₀ n * cosineMode n x) from by ring,
      abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (by rw [abs_mul];
          calc |a₀ n| * |cosineMode n x|
              ≤ M * 1 := mul_le_mul (ha₀ n) (hcos_le n) (abs_nonneg _) hM
            _ = M := mul_one _)
      (Real.exp_nonneg _)
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi
    isPreconnected_Ioi hg hg' (Set.mem_Ioi.2 (by linarith : t₀ / 2 < t₀))
    hg0 (Set.mem_Ioi.2 (by linarith : t₀ / 2 < t₀))
end Chemotaxis.IntervalSourceCoefficientTimeC1
end

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalSourceCoefficientTimeC1
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalDuhamelClosedC2 (duhamelSpectralCoeff duhamelSpectralCoeff_eigenvalue_summable)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalDuhamelClosedC2 (cosineCoeff_summable_of_eigenvalue_summable)
open Chemotaxis.IntervalDomainRegularityBootstrap (reciprocalSquareTerm reciprocalSquareTerm_summable)
/-- The restart coefficient: `e^{−τλₙ} a₀ₙ + bₙ(τ)`. -/
noncomputable def localRestartCoeff
    (a₀ : ℕ → ℝ) (a : ℝ → ℕ → ℝ) (τ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n +
    duhamelSpectralCoeff a τ n
/-- **G4i: Time derivative of the full restart cosine series.**
For the restart coefficient `cₙ(τ) = e^{−τλₙ} a₀ₙ + bₙ(τ)`, the series
`τ ↦ ∑' n, cₙ(τ) cos(nπx)` has time derivative
`∑' n, (aₙ(τ₀) − λₙ cₙ(τ₀)) cos(nπx)` at every `τ₀ > 0`.

This is the **spectral PDE identity**: since `Δu = −∑ λₙ cₙ cos` and
`source = ∑ aₙ cos`, the derivative equals `source + Δu`, i.e., `∂ₜu = Δu + f`. -/
theorem restartCosineSeries_hasDerivAt_time
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M)
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (x : ℝ) :
    HasDerivAt
      (fun τ => ∑' n, localRestartCoeff a₀ a τ n * cosineMode n x)
      (∑' n, (a τ₀ n - unitIntervalCosineEigenvalue n *
        localRestartCoeff a₀ a τ₀ n) * cosineMode n x) τ₀ := by
  have hcos_le : ∀ n, |cosineMode n x| ≤ 1 := fun n => by
    simp only [cosineMode]; exact Real.abs_cos_le_one _
  have ht₀2 : 0 < τ₀ / 2 := by linarith
  -- Helper: summability of homogeneous term at any τ > 0
  have hsum_hom_at : ∀ τ : ℝ, 0 < τ → Summable (fun n =>
      Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x) := by
    intro τ hτ
    refine Summable.of_norm_bounded
      (g := fun n => Real.exp (-τ * unitIntervalCosineEigenvalue n) * M)
      ((Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineHeatTrace_single_exp_summable
        hτ).mul_right M) (fun n => ?_)
    rw [Real.norm_eq_abs,
      show Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x =
        Real.exp (-τ * unitIntervalCosineEigenvalue n) *
          (a₀ n * cosineMode n x) from by ring,
      abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (by rw [abs_mul];
          calc |a₀ n| * |cosineMode n x|
              ≤ M * 1 := mul_le_mul (ha₀ n) (hcos_le n) (abs_nonneg _) hM
            _ = M := mul_one _)
      (Real.exp_nonneg _)
  -- Helper: summability of Duhamel term at any τ > 0
  have hsum_duh_at : ∀ τ : ℝ, 0 < τ → Summable (fun n =>
      duhamelSpectralCoeff a τ n * cosineMode n x) := by
    intro τ hτ
    have ⟨_, habs⟩ := cosineCoeff_summable_of_eigenvalue_summable
      (duhamelSpectralCoeff_eigenvalue_summable src hτ)
    exact Summable.of_norm (habs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hcos_le n)))
  -- The localRestartCoeff series splits into homogeneous + Duhamel at every τ > 0.
  have hfun_eq : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ∑' n, localRestartCoeff a₀ a τ n * cosineMode n x =
      (∑' n, Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x) +
        (∑' n, duhamelSpectralCoeff a τ n * cosineMode n x) := by
    intro τ hτ
    have hτ' : 0 < τ := Set.mem_Ioi.1 hτ
    rw [show (fun n => localRestartCoeff a₀ a τ n * cosineMode n x) =
        fun n => Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x +
          duhamelSpectralCoeff a τ n * cosineMode n x from funext (fun n => by
            simp only [localRestartCoeff]; ring)]
    exact (hsum_hom_at τ hτ').tsum_add (hsum_duh_at τ hτ')
  -- HasDerivAt of each piece.
  have hd1 := homogeneousCosineSeries_hasDerivAt_time hM ha₀ hτ₀ x
  have hd2 := duhamelSpectralCosineSeries_hasDerivAt_time src hτ₀ x
  -- Combine via HasDerivAt.add + congr_of_eventuallyEq.
  have hcombine := hd1.add hd2
  -- hcombine : HasDerivAt (fun τ => ∑' hom + ∑' duh) (d1 + d2) τ₀
  -- We need HasDerivAt (fun τ => ∑' restart) (∑' a - λ·restart) τ₀
  -- Step 1: change the function via eventuallyEq on Ioi 0.
  have hfun_ev : (fun τ => ∑' n, localRestartCoeff a₀ a τ n * cosineMode n x) =ᶠ[𝓝 τ₀]
      (fun τ => ∑' n, Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x +
        ∑' n, duhamelSpectralCoeff a τ n * cosineMode n x) := by
    apply Filter.eventuallyEq_of_mem (s := Set.Ioi 0)
    · exact Ioi_mem_nhds hτ₀
    · intro τ hτ; exact hfun_eq τ hτ
  have hstep1 : HasDerivAt
      (fun τ => ∑' n, localRestartCoeff a₀ a τ n * cosineMode n x)
      (∑' n, -(unitIntervalCosineEigenvalue n *
        Real.exp (-τ₀ * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x +
        ∑' n, (a τ₀ n - unitIntervalCosineEigenvalue n *
          duhamelSpectralCoeff a τ₀ n) * cosineMode n x) τ₀ :=
    hcombine.congr_of_eventuallyEq hfun_ev
  -- Step 2: simplify the derivative value using tsum_add + tsum_congr.
  -- Summability of hsum1 and hsum2 for tsum_add.
  have hsum1 : Summable (fun n =>
      -(unitIntervalCosineEigenvalue n *
        Real.exp (-τ₀ * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x) := by
    apply Summable.of_norm
    refine ((eigenvalue_mul_exp_summable ht₀2).mul_right M).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    rw [Real.norm_eq_abs, show -(unitIntervalCosineEigenvalue n *
        Real.exp (-τ₀ * unitIntervalCosineEigenvalue n)) * a₀ n * cosineMode n x =
        -(unitIntervalCosineEigenvalue n *
          Real.exp (-τ₀ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x) from by ring,
      abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hlam_nn, abs_of_nonneg (Real.exp_nonneg _)]
    have hexp_mono : Real.exp (-τ₀ * unitIntervalCosineEigenvalue n) ≤
        Real.exp (-(τ₀ / 2) * unitIntervalCosineEigenvalue n) :=
      Real.exp_le_exp_of_le (by nlinarith)
    calc unitIntervalCosineEigenvalue n *
          Real.exp (-τ₀ * unitIntervalCosineEigenvalue n) *
            |a₀ n| * |cosineMode n x|
        ≤ unitIntervalCosineEigenvalue n *
            Real.exp (-(τ₀ / 2) * unitIntervalCosineEigenvalue n) * M * 1 := by
          apply mul_le_mul (mul_le_mul ?_ (ha₀ n) (abs_nonneg _) (by positivity))
            (hcos_le n) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hexp_mono hlam_nn
      _ = unitIntervalCosineEigenvalue n *
            Real.exp (-(τ₀ / 2) * unitIntervalCosineEigenvalue n) * M := mul_one _
  have hsum2 : Summable (fun n =>
      (a τ₀ n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a τ₀ n) * cosineMode n x) := by
    apply Summable.of_norm
    exact (duhamelSpectralCoeff_deriv_abs_summable src hτ₀).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hcos_le n))
  -- Rewrite derivative sum using tsum_add + tsum_congr (localRestartCoeff = hom + duh).
  rw [show (∑' n, (a τ₀ n - unitIntervalCosineEigenvalue n *
        localRestartCoeff a₀ a τ₀ n) * cosineMode n x) =
      ∑' n, -(unitIntervalCosineEigenvalue n *
        Real.exp (-τ₀ * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x +
      ∑' n, (a τ₀ n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a τ₀ n) * cosineMode n x from by
      rw [← hsum1.tsum_add hsum2]
      congr 1; ext n; simp only [localRestartCoeff]; ring]
  exact hstep1
/-- **G4k-value: Joint continuity of the Duhamel value cosine series.**
`(τ, x) ↦ ∑' n, bₙ(τ) cos(nπx)` is jointly continuous on `(0,∞) × ℝ`.
Proved via local `continuousOn_tsum` on each compact-in-time neighborhood:
for `τ ∈ (τ₀/2, τ₀+1)` the bound `|bₙ(τ)| ≤ (τ₀+1) · envelope n` is
summable, so the series converges uniformly near `(τ₀, x₀)`. -/
theorem duhamelSeries_jointContinuousOn
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) :
    ContinuousOn
      (Function.uncurry
        (fun (τ : ℝ) (x : ℝ) =>
          ∑' n, duhamelSpectralCoeff a τ n * cosineMode n x))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  change ContinuousOn
    (fun p : ℝ × ℝ => ∑' n, duhamelSpectralCoeff a p.1 n * cosineMode n p.2)
    (Set.Ioi 0 ×ˢ Set.univ)
  apply continuousOn_of_forall_continuousAt
  intro p hp
  obtain ⟨hτ₀, _⟩ := Set.mem_prod.mp hp
  -- τ₀ = p.1, which is > 0.
  have hτ₀ : 0 < p.1 := Set.mem_Ioi.mp hτ₀
  -- Work on the open neighborhood Ioo (p.1/2) (p.1+1) ×ˢ univ.
  set T := p.1 + 1 with hT_def
  have hT_pos : 0 < T := by linarith
  -- On Ioo (p.1/2) T ×ˢ univ, use continuousOn_tsum.
  -- Summable majorant: T * envelope n (works for all τ ∈ [0, T]).
  have henv_nn : ∀ n, 0 ≤ src.envelope n := fun n =>
    le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl n)
  have hu : Summable (fun n => T * src.envelope n) :=
    src.henv_summable.mul_left T
  -- On the open product set, the tsum is continuous.
  have hcont_on : ContinuousOn
      (fun q : ℝ × ℝ => ∑' n, duhamelSpectralCoeff a q.1 n * cosineMode n q.2)
      (Set.Ioo (p.1 / 2) T ×ˢ Set.univ) := by
    apply continuousOn_tsum
    · intro n
      apply ContinuousOn.mul
      · -- duhamelSpectralCoeff a · n is continuous in the time coordinate.
        have hb_cont : Continuous (fun τ => duhamelSpectralCoeff a τ n) :=
          continuous_iff_continuousAt.2
            (fun τ => (duhamelSpectralCoeff_hasDerivAt src τ n).continuousAt)
        exact (hb_cont.comp continuous_fst).continuousOn
      · exact ((Real.continuous_cos.comp
          (continuous_const.mul continuous_snd)).continuousOn)
    · exact hu
    · intro n q hq
      obtain ⟨hτ, _⟩ := Set.mem_prod.mp hq
      rw [Real.norm_eq_abs, abs_mul]
      -- Bound |bₙ(τ)| ≤ τ * envelope n ≤ T * envelope n.
      have hτ_pos : 0 < q.1 := lt_trans (by linarith [hτ₀]) (Set.mem_Ioo.mp hτ).1
      have hτ_le_T : q.1 ≤ T := (Set.mem_Ioo.mp hτ).2.le
      have hcoef_bound : |duhamelSpectralCoeff a q.1 n| ≤ T * src.envelope n := by
        have hintegrand_cont : ContinuousOn
            (fun s => Real.exp (-(q.1 - s) * unitIntervalCosineEigenvalue n) * a s n)
            (Set.Icc 0 q.1) :=
          ((Real.continuous_exp.comp
            (by fun_prop : Continuous (fun s => -(q.1 - s) * unitIntervalCosineEigenvalue n))).mul
            (continuous_iff_continuousAt.2
              (fun s => (src.hderiv s n).continuousAt))).continuousOn
        have hint : |duhamelSpectralCoeff a q.1 n| ≤
            ∫ s in (0:ℝ)..q.1, src.envelope n := by
          simp only [duhamelSpectralCoeff]
          calc |∫ s in (0:ℝ)..q.1,
                  Real.exp (-(q.1 - s) * unitIntervalCosineEigenvalue n) * a s n|
              ≤ ∫ s in (0:ℝ)..q.1,
                  |Real.exp (-(q.1 - s) * unitIntervalCosineEigenvalue n) * a s n| :=
                intervalIntegral.abs_integral_le_integral_abs hτ_pos.le
            _ ≤ ∫ s in (0:ℝ)..q.1, src.envelope n := by
                apply intervalIntegral.integral_mono_on hτ_pos.le
                · exact hintegrand_cont.abs.intervalIntegrable_of_Icc hτ_pos.le
                · exact continuous_const.intervalIntegrable 0 q.1
                · intro s hs
                  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
                  calc Real.exp (-(q.1 - s) * unitIntervalCosineEigenvalue n) * |a s n|
                      ≤ 1 * src.envelope n := by
                        apply mul_le_mul
                        · exact Real.exp_le_one_iff.2 (by
                            have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
                              unfold unitIntervalCosineEigenvalue; positivity
                            nlinarith [hs.1, hs.2])
                        · exact src.henv_bound s (by linarith [hs.1]) n
                        · exact abs_nonneg _
                        · linarith
                    _ = src.envelope n := one_mul _
        calc |duhamelSpectralCoeff a q.1 n|
            ≤ ∫ s in (0:ℝ)..q.1, src.envelope n := hint
          _ = src.envelope n * q.1 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ src.envelope n * T :=
              mul_le_mul_of_nonneg_left hτ_le_T (henv_nn n)
          _ = T * src.envelope n := mul_comm _ _
      have hcos : |cosineMode n q.2| ≤ 1 := by
        unfold cosineMode; exact Real.abs_cos_le_one _
      calc |duhamelSpectralCoeff a q.1 n| * |cosineMode n q.2|
          ≤ T * src.envelope n * 1 :=
            mul_le_mul hcoef_bound hcos (abs_nonneg _)
              (mul_nonneg hT_pos.le (henv_nn n))
        _ = T * src.envelope n := mul_one _
  -- The open set Ioo (p.1/2) T ×ˢ univ is a neighborhood of p.
  have hmem : p ∈ Set.Ioo (p.1 / 2) T ×ˢ Set.univ := by
    constructor
    · exact Set.mem_Ioo.mpr ⟨by linarith, by simp [hT_def]⟩
    · exact Set.mem_univ _
  have hopen : IsOpen (Set.Ioo (p.1 / 2) T ×ˢ (Set.univ : Set ℝ)) :=
    IsOpen.prod isOpen_Ioo isOpen_univ
  exact hcont_on.continuousAt (hopen.mem_nhds hmem)
/-- **G4l-hom: Joint continuity of the homogeneous cosine-heat series on `(0,∞) × ℝ`.**
`(τ, x) ↦ ∑' n, e^{−τλₙ} a₀ₙ cos(nπx)` is jointly continuous on `(0,∞) × ℝ`.

Proof: at each `(τ₀, x₀)` with `τ₀ > 0`, work on the open neighborhood
`Ioo (τ₀/2) (τ₀+1) ×ˢ univ`.  On this set the uniform majorant
`e^{−(τ₀/2)λₙ} M` is summable, so `continuousOn_tsum` applies. -/
theorem homogeneousSeries_jointContinuousOn
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M) :
    ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) =>
        ∑' n, Real.exp (-τ * unitIntervalCosineEigenvalue n) *
          a₀ n * cosineMode n x))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  change ContinuousOn
    (fun p : ℝ × ℝ => ∑' n,
      Real.exp (-p.1 * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n p.2)
    (Set.Ioi 0 ×ˢ Set.univ)
  apply continuousOn_of_forall_continuousAt
  intro p hp
  obtain ⟨hτ₀mem, _⟩ := Set.mem_prod.mp hp
  have hτ₀ : 0 < p.1 := Set.mem_Ioi.mp hτ₀mem
  have ht2 : 0 < p.1 / 2 := by linarith
  set T := p.1 + 1 with hT_def
  -- Summable majorant: e^{-(p.1/2)*λₙ} * M
  have hu : Summable (fun n =>
      Real.exp (-(p.1 / 2) * unitIntervalCosineEigenvalue n) * M) :=
    (Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineHeatTrace_single_exp_summable
      ht2).mul_right M
  -- Joint continuity on Ioo (p.1/2) T ×ˢ univ via continuousOn_tsum
  have hcont_on : ContinuousOn
      (fun q : ℝ × ℝ => ∑' n,
        Real.exp (-q.1 * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n q.2)
      (Set.Ioo (p.1 / 2) T ×ˢ (Set.univ : Set ℝ)) := by
    apply continuousOn_tsum
    · intro n
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · exact (Real.continuous_exp.comp
            (by fun_prop : Continuous (fun q : ℝ × ℝ =>
              -q.1 * unitIntervalCosineEigenvalue n))).continuousOn
        · exact continuousOn_const
      · exact (Real.continuous_cos.comp
          (by fun_prop : Continuous (fun q : ℝ × ℝ =>
            (n : ℝ) * Real.pi * q.2))).continuousOn
    · exact hu
    · intro n q hq
      obtain ⟨hτ, _⟩ := Set.mem_prod.mp hq
      have hτ_ge : p.1 / 2 < q.1 := (Set.mem_Ioo.mp hτ).1
      have hlam : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
        unfold unitIntervalCosineEigenvalue; positivity
      rw [Real.norm_eq_abs,
        show Real.exp (-q.1 * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n q.2 =
          Real.exp (-q.1 * unitIntervalCosineEigenvalue n) *
            (a₀ n * cosineMode n q.2) from by ring,
        abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul]
      have hexp_mono : Real.exp (-q.1 * unitIntervalCosineEigenvalue n) ≤
          Real.exp (-(p.1 / 2) * unitIntervalCosineEigenvalue n) :=
        Real.exp_le_exp_of_le (by nlinarith)
      have hcos_le : |cosineMode n q.2| ≤ 1 := by
        unfold cosineMode; exact Real.abs_cos_le_one _
      calc Real.exp (-q.1 * unitIntervalCosineEigenvalue n) * (|a₀ n| * |cosineMode n q.2|)
          ≤ Real.exp (-(p.1 / 2) * unitIntervalCosineEigenvalue n) * (M * 1) :=
            mul_le_mul hexp_mono
              (mul_le_mul (ha₀ n) hcos_le (abs_nonneg _) hM)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Real.exp_nonneg _)
        _ = Real.exp (-(p.1 / 2) * unitIntervalCosineEigenvalue n) * M := by ring
  have hmem : p ∈ Set.Ioo (p.1 / 2) T ×ˢ (Set.univ : Set ℝ) :=
    ⟨Set.mem_Ioo.mpr ⟨by linarith, by simp [hT_def]⟩, Set.mem_univ _⟩
  have hopen : IsOpen (Set.Ioo (p.1 / 2) T ×ˢ (Set.univ : Set ℝ)) :=
    IsOpen.prod isOpen_Ioo isOpen_univ
  exact hcont_on.continuousAt (hopen.mem_nhds hmem)
/-- **G4l-restart: Joint continuity of the full restart cosine series on `(0,∞) × ℝ`.**
`(τ, x) ↦ ∑' n, (e^{−τλₙ} a₀ₙ + bₙ(τ)) cos(nπx)` is jointly continuous on
`(0,∞) × ℝ`.  Splits as homogeneous + Duhamel and applies `ContinuousOn.add`. -/
theorem restartSeries_jointContinuousOn
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M)
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) :
    ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) =>
        ∑' n, localRestartCoeff a₀ a τ n * cosineMode n x))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  change ContinuousOn
    (fun p : ℝ × ℝ => ∑' n, localRestartCoeff a₀ a p.1 n * cosineMode n p.2)
    (Set.Ioi 0 ×ˢ Set.univ)
  have hcos_le : ∀ n (x : ℝ), |cosineMode n x| ≤ 1 := fun n x => by
    unfold cosineMode; exact Real.abs_cos_le_one _
  -- Summability of the homogeneous piece at any τ > 0 and any x
  have hsum_hom : ∀ (τ x : ℝ), 0 < τ → Summable (fun n =>
      Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x) := by
    intro τ x hτ
    refine Summable.of_norm_bounded
      (g := fun n => Real.exp (-τ * unitIntervalCosineEigenvalue n) * M)
      ((Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineHeatTrace_single_exp_summable
        hτ).mul_right M) (fun n => ?_)
    rw [Real.norm_eq_abs,
      show Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n x =
        Real.exp (-τ * unitIntervalCosineEigenvalue n) *
          (a₀ n * cosineMode n x) from by ring,
      abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by calc |a₀ n| * |cosineMode n x|
              ≤ M * 1 := mul_le_mul (ha₀ n) (hcos_le n x) (abs_nonneg _) hM
            _ = M := mul_one _)
      (Real.exp_nonneg _)
  -- Summability of the Duhamel piece at any τ > 0 and any x
  have hsum_duh : ∀ (τ x : ℝ), 0 < τ → Summable (fun n =>
      duhamelSpectralCoeff a τ n * cosineMode n x) := by
    intro τ x hτ
    have ⟨_, habs⟩ := cosineCoeff_summable_of_eigenvalue_summable
      (duhamelSpectralCoeff_eigenvalue_summable src hτ)
    exact Summable.of_norm (habs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hcos_le n x)))
  -- The tsum over restart coefficients equals hom tsum + duh tsum
  have hfun_tsum : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) →
      ∑' n, localRestartCoeff a₀ a p.1 n * cosineMode n p.2 =
      (∑' n, Real.exp (-p.1 * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n p.2) +
        (∑' n, duhamelSpectralCoeff a p.1 n * cosineMode n p.2) := by
    intro p hp
    have hτ' : 0 < p.1 := Set.mem_Ioi.mp (Set.mem_prod.mp hp).1
    conv_lhs =>
      rw [show (fun n => localRestartCoeff a₀ a p.1 n * cosineMode n p.2) =
          fun n => Real.exp (-p.1 * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n p.2 +
            duhamelSpectralCoeff a p.1 n * cosineMode n p.2 from by
          ext n; simp only [localRestartCoeff]; ring]
    exact Summable.tsum_add (hsum_hom p.1 p.2 hτ') (hsum_duh p.1 p.2 hτ')
  -- Get joint continuity of each piece as functions on ℝ × ℝ
  have hcont_hom : ContinuousOn
      (fun p : ℝ × ℝ => ∑' n,
        Real.exp (-p.1 * unitIntervalCosineEigenvalue n) * a₀ n * cosineMode n p.2)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    homogeneousSeries_jointContinuousOn hM ha₀
  have hcont_duh : ContinuousOn
      (fun p : ℝ × ℝ => ∑' n, duhamelSpectralCoeff a p.1 n * cosineMode n p.2)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    duhamelSeries_jointContinuousOn src
  -- The function equals the sum of the two pieces; combine with ContinuousOn.congr
  apply ContinuousOn.congr (hcont_hom.add hcont_duh)
  intro p hp
  simp only [Pi.add_apply]
  exact hfun_tsum p hp
end Chemotaxis.IntervalSourceCoefficientTimeC1
end


