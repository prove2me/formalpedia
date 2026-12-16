-- Prove2me | Definitions.hex_2f.hex_a0.Def_Chemotaxis_Paper2_IntervalMildRegularityBootstrap
-- name    : Chemotaxis_Paper2_IntervalMildRegularityBootstrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:50:58.385927+00:00
-- url     : https://prove2.me/theorems/2fa093dd-c88b-5404-a7df-c55361827aaa
-- title:
--   Restarted cosine representations and spatial regularity
-- statement:
--   On the Neumann interval $[0,1]$, let $\lambda_n=(n\pi)^2$ for $n\geq 0$. A restart with gap $\tau>0$, initial coefficients $a_{0,n}$ and source coefficients $a_n(s)$ defines the coefficients
--   $$
--   b_n=e^{-\tau\lambda_n}a_{0,n}+\int_0^\tau e^{-(\tau-s)\lambda_n}a_n(s)\,ds.
--   $$
--   A restarted representation of a slice requires a uniform bound $|a_{0,n}|\leq M$ for all $n$, the stipulated $C^1$ regularity of the source coefficients in time, and agreement on $[0,1]$ with $\sum_{n\geq 0}b_n\cos(n\pi x)$. A family of such representations requires one for every $0<t<T$. For a gradient mild solution, the half-step data use $\tau=t/2$ and the Neumann cosine coefficients of $u(t/2)$. The mild solution bound $M$ gives $|a_{0,n}|\leq 2M$ for every $n$. The remaining half-step requirements are the time regularity of the restarted source coefficients and exact agreement with the target slice.
--
--   The auxiliary summability statements give $\sum_{n\geq 0}\lambda_n e^{-\tau\lambda_n}<\infty$ for every $\tau>0$, eigenvalue-weighted absolute summability of the homogeneous coefficients under the uniform bound, and $\sum_{n\geq 0}\lambda_n|b_n|<\infty$ under the source hypothesis. Their role is to give $C^2$ regularity on $[0,1]$ and the interior derivative limits $u_x(t,0^+)=u_x(t,1^-)=0$ at each $0<t<T$ for which the representation holds. The separate statement about zero derivative values of the real-line lift at the endpoints assumes that both endpoint values of the slice are nonzero.
-- source:
--   Chemotaxis/Paper2/IntervalMildRegularityBootstrap.lean, lines 36-479, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_92.hex_86.Def_Chemotaxis_PDE_Interval_IntervalCosineSliceRegularity
import Definitions.hex_c7.hex_37.Def_Chemotaxis_Paper2_IntervalMildPicard
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalMildPicard
noncomputable section
namespace Chemotaxis.IntervalMildRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The coefficient sequence obtained after restarting a mild formula at a positive
time gap `τ`: heat-smoothed restart datum plus a spectral Duhamel coefficient. -/
def restartDuhamelCoeff (a₀ : ℕ → ℝ) (a : ℝ → ℕ → ℝ) (τ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n +
    duhamelSpectralCoeff a τ n
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Heat smoothing supplies the missing polynomial weight:
`∑ λₙ e^{-τλₙ} < ∞` for every `τ > 0`. -/
theorem unitIntervalCosineEigenvalue_mul_exp_summable {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun n : ℕ =>
      unitIntervalCosineEigenvalue n *
        Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by
  set r : ℝ := τ * Real.pi ^ 2 with hr_def
  have hr : 0 < r := by
    rw [hr_def]
    positivity
  have hbase : Summable (fun n : ℕ =>
      Real.pi ^ 2 * ((n : ℝ) ^ 2 * Real.exp (-r * (n : ℝ)))) := by
    simpa using
      (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := r) hr).mul_left
        (Real.pi ^ 2)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · exact mul_nonneg (by unfold unitIntervalCosineEigenvalue; positivity) (Real.exp_nonneg _)
  · have hn_sq_ge : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      by_cases hn : n = 0
      · subst n
        norm_num
      · have hn0 : (0 : ℝ) ≤ n := by positivity
        have hn1 : (1 : ℝ) ≤ n := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
        have hmul : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
          mul_nonneg hn0 (sub_nonneg.mpr hn1)
        nlinarith
    have hlam_eq : unitIntervalCosineEigenvalue n = (n : ℝ) ^ 2 * Real.pi ^ 2 := by
      unfold unitIntervalCosineEigenvalue
      ring
    have hexp_le :
        Real.exp (-τ * unitIntervalCosineEigenvalue n) ≤
          Real.exp (-r * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hmul : r * (n : ℝ) ≤ r * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn_sq_ge hr.le
      rw [hlam_eq]
      rw [hr_def] at hmul ⊢
      nlinarith
    calc unitIntervalCosineEigenvalue n *
          Real.exp (-τ * unitIntervalCosineEigenvalue n)
        = ((n : ℝ) ^ 2 * Real.pi ^ 2) *
          Real.exp (-τ * unitIntervalCosineEigenvalue n) := by rw [hlam_eq]
      _ ≤ ((n : ℝ) ^ 2 * Real.pi ^ 2) * Real.exp (-r * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = Real.pi ^ 2 * ((n : ℝ) ^ 2 * Real.exp (-r * (n : ℝ))) := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The homogeneous restart coefficients satisfy the eigenvalue-weighted
summability condition whenever the restart coefficients are uniformly bounded. -/
theorem restartHomogeneousCoeff_eigenvalue_summable
    {τ M : ℝ} {a₀ : ℕ → ℝ} (hτ : 0 < τ)
    (ha₀ : ∀ n, |a₀ n| ≤ M) :
    Summable (fun n : ℕ =>
      unitIntervalCosineEigenvalue n *
        |Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n|) := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (ha₀ 0)
  have hmajor : Summable (fun n : ℕ =>
      M * (unitIntervalCosineEigenvalue n *
        Real.exp (-τ * unitIntervalCosineEigenvalue n))) :=
    (unitIntervalCosineEigenvalue_mul_exp_summable hτ).mul_left M
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmajor
  · exact mul_nonneg (by unfold unitIntervalCosineEigenvalue; positivity) (abs_nonneg _)
  · have hlam_nonneg : 0 ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue
      positivity
    have hexp_nonneg : 0 ≤ Real.exp (-τ * unitIntervalCosineEigenvalue n) :=
      Real.exp_nonneg _
    calc unitIntervalCosineEigenvalue n *
          |Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n|
        = unitIntervalCosineEigenvalue n *
            (Real.exp (-τ * unitIntervalCosineEigenvalue n) * |a₀ n|) := by
            rw [abs_mul, abs_of_nonneg hexp_nonneg]
      _ ≤ unitIntervalCosineEigenvalue n *
            (Real.exp (-τ * unitIntervalCosineEigenvalue n) * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ha₀ n) hexp_nonneg) hlam_nonneg
      _ = M * (unitIntervalCosineEigenvalue n *
            Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Half-step restart coefficient package: bounded restart data plus a T6 time-C¹
source imply the exact `∑ λₙ |bₙ|` condition needed by the cosine C² engine. -/
theorem restartDuhamelCoeff_eigenvalue_summable
    {τ M : ℝ} {a₀ : ℕ → ℝ} {a : ℝ → ℕ → ℝ}
    (hτ : 0 < τ)
    (ha₀ : ∀ n, |a₀ n| ≤ M)
    (src : DuhamelSourceTimeC1 a) :
    Summable (fun n : ℕ =>
      unitIntervalCosineEigenvalue n *
        |restartDuhamelCoeff a₀ a τ n|) := by
  have hhom := restartHomogeneousCoeff_eigenvalue_summable (τ := τ) hτ ha₀
  have hduh := duhamelSpectralCoeff_eigenvalue_summable (t := τ) src hτ
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hhom.add hduh)
  · exact mul_nonneg (by unfold unitIntervalCosineEigenvalue; positivity) (abs_nonneg _)
  · have hlam_nonneg : 0 ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue
      positivity
    calc unitIntervalCosineEigenvalue n *
          |restartDuhamelCoeff a₀ a τ n|
        ≤ unitIntervalCosineEigenvalue n *
            (|Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n| +
              |duhamelSpectralCoeff a τ n|) := by
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hlam_nonneg
      _ = unitIntervalCosineEigenvalue n *
            |Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n| +
          unitIntervalCosineEigenvalue n * |duhamelSpectralCoeff a τ n| := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-interval `C²` bridge for any slice represented by the restarted
coefficient series. -/
theorem restartDuhamelSlice_conjunct7
    {τ M : ℝ} {a₀ : ℕ → ℝ} {a : ℝ → ℕ → ℝ}
    {w : intervalDomainPoint → ℝ}
    (hτ : 0 < τ)
    (ha₀ : ∀ n, |a₀ n| ≤ M)
    (src : DuhamelSourceTimeC1 a)
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x : ℝ => ∑' n : ℕ, restartDuhamelCoeff a₀ a τ n * cosineMode n x)
        (Set.Icc (0 : ℝ) 1))
    (hne0 : intervalDomainLift w 0 ≠ 0)
    (hne1 : intervalDomainLift w 1 ≠ 0) :
    ContDiffOn ℝ 2 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1)
      ∧ deriv (intervalDomainLift w) 0 = 0
      ∧ deriv (intervalDomainLift w) 1 = 0 :=
  Chemotaxis.IntervalCosineSliceRegularity.intervalDomainCosineSlice_conjunct7
    (restartDuhamelCoeff_eigenvalue_summable hτ ha₀ src) hagree hne0 hne1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Left Neumann limit for a slice represented by the restarted coefficient
series. -/
theorem restartDuhamelSlice_neumann_limit_left
    {τ M : ℝ} {a₀ : ℕ → ℝ} {a : ℝ → ℕ → ℝ}
    {w : intervalDomainPoint → ℝ}
    (hτ : 0 < τ)
    (ha₀ : ∀ n, |a₀ n| ≤ M)
    (src : DuhamelSourceTimeC1 a)
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x : ℝ => ∑' n : ℕ, restartDuhamelCoeff a₀ a τ n * cosineMode n x)
        (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
  Chemotaxis.IntervalCosineSliceRegularity.intervalDomainCosineSlice_neumann_limit_left
    (restartDuhamelCoeff_eigenvalue_summable hτ ha₀ src) hagree
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Right Neumann limit for a slice represented by the restarted coefficient
series. -/
theorem restartDuhamelSlice_neumann_limit_right
    {τ M : ℝ} {a₀ : ℕ → ℝ} {a : ℝ → ℕ → ℝ}
    {w : intervalDomainPoint → ℝ}
    (hτ : 0 < τ)
    (ha₀ : ∀ n, |a₀ n| ≤ M)
    (src : DuhamelSourceTimeC1 a)
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x : ℝ => ∑' n : ℕ, restartDuhamelCoeff a₀ a τ n * cosineMode n x)
        (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) :=
  Chemotaxis.IntervalCosineSliceRegularity.intervalDomainCosineSlice_neumann_limit_right
    (restartDuhamelCoeff_eigenvalue_summable hτ ha₀ src) hagree
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A concrete restarted cosine representation of one spatial slice.  This is the
remaining frontier after the coefficient summability bridge: it records the
half-step gap, bounded restart coefficients, a T6 time-C¹ source package, and
the actual agreement of the slice with the resulting cosine series. -/
structure RestartCosineRepresentation (w : intervalDomainPoint → ℝ) where
  τ : ℝ
  hτ : 0 < τ
  M : ℝ
  a₀ : ℕ → ℝ
  a : ℝ → ℕ → ℝ
  ha₀ : ∀ n, |a₀ n| ≤ M
  src : DuhamelSourceTimeC1 a
  hagree : Set.EqOn (intervalDomainLift w)
    (fun x : ℝ => ∑' n : ℕ, restartDuhamelCoeff a₀ a τ n * cosineMode n x)
    (Set.Icc (0 : ℝ) 1)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A restarted cosine representation gives the closed-interval `C²` and endpoint
derivative package for a positive slice. -/
theorem RestartCosineRepresentation.conjunct7
    {w : intervalDomainPoint → ℝ} (R : RestartCosineRepresentation w)
    (hne0 : intervalDomainLift w 0 ≠ 0)
    (hne1 : intervalDomainLift w 1 ≠ 0) :
    ContDiffOn ℝ 2 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1)
      ∧ deriv (intervalDomainLift w) 0 = 0
      ∧ deriv (intervalDomainLift w) 1 = 0 :=
  restartDuhamelSlice_conjunct7 R.hτ R.ha₀ R.src R.hagree hne0 hne1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A restarted cosine representation gives the genuine left one-sided Neumann
limit. -/
theorem RestartCosineRepresentation.neumann_limit_left
    {w : intervalDomainPoint → ℝ} (R : RestartCosineRepresentation w) :
    Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
  restartDuhamelSlice_neumann_limit_left R.hτ R.ha₀ R.src R.hagree
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A restarted cosine representation gives the genuine right one-sided Neumann
limit. -/
theorem RestartCosineRepresentation.neumann_limit_right
    {w : intervalDomainPoint → ℝ} (R : RestartCosineRepresentation w) :
    Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) :=
  restartDuhamelSlice_neumann_limit_right R.hτ R.ha₀ R.src R.hagree
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every positive-time slice has a restarted cosine representation. -/
def HasRestartCosineRepresentations (T : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∀ t, 0 < t → t < T → Nonempty (RestartCosineRepresentation (u t))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The half-step restart coefficients of a gradient mild solution, obtained by
taking the Neumann cosine coefficients of the slice `u(t/2)`. -/
def gradientMildHalfStepInitialCoeff
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀) (t : ℝ) : ℕ → ℝ :=
  Chemotaxis.IntervalNeumannFullKernel.cosineCoeffs
    (intervalDomainLift (D.u (t / 2)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform boundedness of the half-step restart coefficients.  This is the
easy part of the restart construction: the `L¹` coefficient bound plus
`GradientMildSolutionData.hbound` gives `|a₀ₙ| ≤ 2M`. -/
theorem gradientMildHalfStepInitialCoeff_abs_le
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    {t : ℝ} (ht : 0 < t) (htT : t < D.T) :
    ∀ n, |gradientMildHalfStepInitialCoeff D t n| ≤ 2 * D.M := by
  intro n
  have ht_half_pos : 0 < t / 2 := by positivity
  have ht_half_le : t / 2 ≤ D.T := by
    have ht_le_T : t ≤ D.T := le_of_lt htT
    nlinarith
  have hcont_sub :
      Continuous (D.u (t / 2)) :=
    D.hcont (t / 2) ht_half_pos ht_half_le
  have hcont_on :
      ContinuousOn (fun x : ℝ =>
        ((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ))
        (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq :
        Set.domRestrict (Set.Icc (0 : ℝ) 1)
            (fun x : ℝ =>
              ((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ)) =
          fun x : intervalDomainPoint =>
            ((D.u (t / 2) x : ℝ) : ℂ) := by
      ext x
      change ((intervalDomainLift (D.u (t / 2)) x.1 : ℝ) : ℂ) =
        ((D.u (t / 2) x : ℝ) : ℂ)
      rw [intervalDomainLift_coe_apply (D.u (t / 2)) x]
    rw [heq]
    exact Complex.continuous_ofReal.comp hcont_sub
  have hfint :
      IntervalIntegrable
        (fun x : ℝ => ((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ))
        volume (0 : ℝ) 1 :=
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)])
  have hcoeff :=
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff_abs_le_two_integral_norm
      (f := fun x : ℝ => ((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ))
      hfint n
  have hM_nonneg : 0 ≤ D.M := le_of_lt D.hM
  have hnorm_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ)‖ ≤ D.M := by
    intro x hx
    have hnorm_eq : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := by
      intro r
      have hsq : ‖(r : ℂ)‖ ^ 2 = |r| ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_ofReal]
        rw [sq_abs]
        ring
      have hnon1 : 0 ≤ ‖(r : ℂ)‖ := norm_nonneg _
      have hnon2 : 0 ≤ |r| := abs_nonneg _
      nlinarith
    have hxb : |D.u (t / 2) ⟨x, hx⟩| ≤ D.M :=
      D.hbound (t / 2) ht_half_pos ht_half_le ⟨x, hx⟩
    simpa [intervalDomainLift, hx, hnorm_eq] using hxb
  have hint_norm :
      IntervalIntegrable
        (fun x : ℝ =>
          ‖((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ)‖)
        volume (0 : ℝ) 1 :=
    hfint.norm
  have hintegral_le :
      ∫ x in (0 : ℝ)..1,
          ‖((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ)‖ ≤ D.M := by
    have hconst_int :
        IntervalIntegrable (fun _ : ℝ => D.M) volume (0 : ℝ) 1 :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on
      (show (0 : ℝ) ≤ 1 by norm_num) hint_norm hconst_int hnorm_bound
    have hconst :
        ∫ x in (0 : ℝ)..1, D.M = D.M := by
      simp
    simpa [hconst] using hmono
  calc
    |gradientMildHalfStepInitialCoeff D t n|
        ≤ 2 * ∫ x in (0 : ℝ)..1,
            ‖((intervalDomainLift (D.u (t / 2)) x : ℝ) : ℂ)‖ := by
          simpa [gradientMildHalfStepInitialCoeff,
            Chemotaxis.IntervalNeumannFullKernel.cosineCoeffs] using hcoeff
    _ ≤ 2 * D.M := by nlinarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The two analytic half-step obligations needed to restart a gradient mild
solution as a classical cosine-Duhamel series.  `src` is the T6 time-`C¹`
coefficient package for the restarted source; `hagree` is the exact equality of
the target slice with the corresponding half-step cosine series. -/
structure GradientMildHalfStepRestartData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀) where
  a : ℝ → ℝ → ℕ → ℝ
  src : ∀ t, 0 < t → t < D.T → DuhamelSourceTimeC1 (a t)
  hagree : ∀ t, 0 < t → t < D.T →
    Set.EqOn (intervalDomainLift (D.u t))
      (fun x : ℝ =>
        ∑' n : ℕ,
          restartDuhamelCoeff (gradientMildHalfStepInitialCoeff D t)
            (a t) (t / 2) n * cosineMode n x)
      (Set.Icc (0 : ℝ) 1)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Construct `HasRestartCosineRepresentations` for a `GradientMildSolutionData`
from the exact half-step source regularity and cosine-series agreement. -/
theorem hasRestartCosineRepresentations_of_gradientMildHalfStepRestartData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    (R : GradientMildHalfStepRestartData D) :
    HasRestartCosineRepresentations D.T D.u := by
  intro t ht htT
  refine ⟨?_⟩
  refine
    { τ := t / 2
      hτ := ?_
      M := 2 * D.M
      a₀ := gradientMildHalfStepInitialCoeff D t
      a := R.a t
      ha₀ := gradientMildHalfStepInitialCoeff_abs_le D ht htT
      src := R.src t ht htT
      hagree := R.hagree t ht htT }
  positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Discharge the closed-interval `ContDiffOn` family from restarted cosine
representations of the mild slices. -/
theorem gradientMild_contDiffOn_of_restartCosineRepresentations
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    (H : HasRestartCosineRepresentations D.T D.u) :
    ∀ t, 0 < t → t < D.T →
      ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) := by
  intro t ht0 htT
  have h0 : intervalDomainLift (D.u t) 0 ≠ 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    simp only [intervalDomainLift, hmem, dif_pos]
    exact ne_of_gt (D.hpos t ht0 (le_of_lt htT) ⟨0, hmem⟩)
  have h1 : intervalDomainLift (D.u t) 1 ≠ 0 := by
    have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    simp only [intervalDomainLift, hmem, dif_pos]
    exact ne_of_gt (D.hpos t ht0 (le_of_lt htT) ⟨1, hmem⟩)
  exact ((Classical.choice (H t ht0 htT)).conjunct7 h0 h1).1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Discharge the left Neumann-limit family from restarted cosine
representations of the mild slices. -/
theorem gradientMild_neumann_left_of_restartCosineRepresentations
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    (H : HasRestartCosineRepresentations D.T D.u) :
    ∀ t, 0 < t → t < D.T →
      Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  intro t ht0 htT
  exact (Classical.choice (H t ht0 htT)).neumann_limit_left
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Discharge the right Neumann-limit family from restarted cosine
representations of the mild slices. -/
theorem gradientMild_neumann_right_of_restartCosineRepresentations
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    (H : HasRestartCosineRepresentations D.T D.u) :
    ∀ t, 0 < t → t < D.T →
      Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  intro t ht0 htT
  exact (Classical.choice (H t ht0 htT)).neumann_limit_right
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The exact triple of hypotheses consumed by `mildChemical_ellipticPDE` and
`mildSolution_neumannBC`, discharged from restarted cosine representations. -/
theorem gradientMild_closedC2_neumann_of_restartCosineRepresentations
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    (H : HasRestartCosineRepresentations D.T D.u) :
    (∀ t, 0 < t → t < D.T →
      ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1))
    ∧ (∀ t, 0 < t → t < D.T →
      Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    ∧ (∀ t, 0 < t → t < D.T →
      Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :=
  ⟨gradientMild_contDiffOn_of_restartCosineRepresentations D H,
    gradientMild_neumann_left_of_restartCosineRepresentations D H,
    gradientMild_neumann_right_of_restartCosineRepresentations D H⟩
end Chemotaxis.IntervalMildRegularityBootstrap
end
end


