-- Prove2me | Definitions.hex_3a.hex_20.Def_Chemotaxis_Paper2_IntervalChiNegKernelContinuityOnWindows
-- name    : Chemotaxis_Paper2_IntervalChiNegKernelContinuityOnWindows
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:10:28.796056+00:00
-- url     : https://prove2.me/theorems/3a2095a9-e9b0-5d19-a1fc-009e6c091acd
-- title:
--   Gaussian bounds and joint continuity for the reflected Neumann heat-kernel derivative
-- statement:
--   Write $G_\tau$ for the real-line heat kernel and $A(\tau)$ for its pointwise gradient bound prefactor. For $\tau_0>0$ and real $T$, there exists $M\ge0$ with $A(\tau)\exp(1/(2\tau))\le M$ for every $\tau\in[\tau_0,T]$. For every $a,c\in\mathbb R$, $\partial_zG_\tau(ax+c)$ is jointly continuous on $[\tau_0,T]\times\mathbb R$. For any $M$ satisfying the stated prefactor bound, any $y\in[0,1]$, any $|a|\le1$, any $k\in\mathbb Z$, and any $(\tau,x)\in[\tau_0,T]\times[0,1]$, one has
--
--   $$
--   \bigl|\partial_zG_\tau(ax+y+2k)\bigr|\le M\exp\!\left(-\frac{(2k)^2}{16T}\right).
--   $$
--
--   On the same slab and for $y\in[0,1]$, the absolute value of the full Neumann derivative series is bounded by the sum of the two Gaussian image majorants. If also $\tau_0\le T$, the series is jointly continuous in $(\tau,x)$ for each such $y$. On that slab the associated conjugate kernel operator is jointly continuous in $(\tau,x)$ for any $Q$ integrable on $[0,1]$ and satisfying $|Q(y)|\le C_Q$ for every real $y$.
--
--   The estimates give summable spatial-image domination and the positive-time joint continuity needed for the Neumann kernel operator on closed spatial slabs.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegKernelContinuityOnWindows.lean, lines 72-277, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b4.hex_dc.Def_Chemotaxis_Paper2_IntervalConjugateKernelJointMeas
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainPoint)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator intervalConjugateKernelOperator_abs_le)
open Chemotaxis.IntervalConjugateKernelJointMeas (intervalConjugateKernelOperator_eq_neg_derivSeries_integral)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open MeasureTheory
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegKernelContinuity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem pref_bound {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc τ₀ T,
      heatGradPointwiseBound τ * Real.exp (2 ^ 2 / (4 * (2 * τ))) ≤ M := by
  have hcont : ContinuousOn
      (fun τ => heatGradPointwiseBound τ * Real.exp (2 ^ 2 / (4 * (2 * τ))))
      (Set.Icc τ₀ T) := by
    apply ContinuousOn.mul
    · unfold heatGradPointwiseBound
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · apply ContinuousOn.div continuousOn_const (by fun_prop)
          intro τ hτ; have : 0 < τ := lt_of_lt_of_le hτ₀ hτ.1; positivity
        · apply ContinuousOn.div continuousOn_const
          · apply Continuous.continuousOn; fun_prop
          · intro τ hτ; have h : 0 < τ := lt_of_lt_of_le hτ₀ hτ.1
            exact Real.sqrt_ne_zero'.mpr (by positivity)
      · apply Continuous.continuousOn; fun_prop
    · apply ContinuousOn.rexp
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro τ hτ; have : 0 < τ := lt_of_lt_of_le hτ₀ hτ.1; positivity
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  exact ⟨max M 0, le_max_right _ _,
    fun τ hτ => le_trans (hM ⟨τ, hτ, rfl⟩) (le_max_left _ _)⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem term_cont (a c : ℝ) {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun z => heatKernel p.1 z) (a * p.2 + c))
      (Set.Icc τ₀ T ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × ℝ => deriv (fun z => heatKernel p.1 z) (a * p.2 + c))
      = fun p : ℝ × ℝ => -((a * p.2 + c) / (2 * p.1)) * heatKernel p.1 (a * p.2 + c) := by
    funext p; exact deriv_heatKernel_global p.1 (a * p.2 + c)
  rw [heq]; unfold heatKernel
  apply ContinuousOn.mul
  · apply ContinuousOn.neg
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp; have h : 0 < p.1 := lt_of_lt_of_le hτ₀ hp.1.1; positivity
  · apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const (by apply Continuous.continuousOn; fun_prop)
      intro p hp; have h : 0 < p.1 := lt_of_lt_of_le hτ₀ hp.1.1
      exact Real.sqrt_ne_zero'.mpr (by positivity)
    · apply ContinuousOn.rexp
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro p hp; have h : 0 < p.1 := lt_of_lt_of_le hτ₀ hp.1.1; positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem win_bound {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hMbd : ∀ τ ∈ Set.Icc τ₀ T,
      heatGradPointwiseBound τ * Real.exp (2 ^ 2 / (4 * (2 * τ))) ≤ M)
    (a : ℝ) (ha : |a| ≤ 1) (k : ℤ) (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc τ₀ T ×ˢ Set.Icc (0 : ℝ) 1) :
    ‖deriv (fun z : ℝ => heatKernel p.1 z) (a * p.2 + y + 2 * (k:ℝ))‖
      ≤ M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T))) := by
  rw [Real.norm_eq_abs]
  have hτpos : 0 < p.1 := lt_of_lt_of_le hτ₀ hp.1.1
  have hwbd : |deriv (fun z : ℝ => heatKernel p.1 z) (a * p.2 + y + 2 * (k:ℝ))|
      ≤ heatGradWindowBound p.1 0 2 k := by
    apply abs_deriv_heatKernel_le_windowShift hτpos 0 2 k
    have he : a * p.2 + y + 2 * (k:ℝ) - (0 + 2 * (k:ℝ)) = a * p.2 + y := by ring
    rw [he]
    have h1 : |a * p.2| ≤ 1 := by
      rw [abs_mul]
      calc |a| * |p.2| ≤ 1 * |p.2| := by apply mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        _ = |p.2| := one_mul _
        _ ≤ 1 := by rw [abs_of_nonneg hp.2.1]; exact hp.2.2
    have h2 : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
    calc |a * p.2 + y| ≤ |a * p.2| + |y| := abs_add_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  refine hwbd.trans ?_
  unfold heatGradWindowBound
  have hP : heatGradPointwiseBound p.1 * Real.exp (2 ^ 2 / (4 * (2 * p.1))) ≤ M := hMbd p.1 hp.1
  have hgauss : Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * p.1)))
      ≤ Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith [hp.1.2]
  calc heatGradPointwiseBound p.1 * Real.exp (2 ^ 2 / (4 * (2 * p.1)))
          * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * p.1)))
        ≤ M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * p.1))) :=
          mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
      _ ≤ M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T))) :=
          mul_le_mul_of_nonneg_left hgauss hM0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem derivSeries_jointCont {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) (hτ₀T : τ₀ ≤ T) (y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => intervalNeumannFullKernelDerivSeries p.1 y p.2)
      (Set.Icc τ₀ T ×ˢ Set.Icc 0 1) := by
  obtain ⟨M, hM0, hMbd⟩ := pref_bound (T := T) hτ₀
  have hsummable : Summable
      (fun k : ℤ => M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T)))) :=
    (latticeExpSummable (by linarith : (0:ℝ) < 4 * T) 0).mul_left M
  have hfun : (fun p : ℝ × ℝ => intervalNeumannFullKernelDerivSeries p.1 y p.2)
      = fun p : ℝ × ℝ =>
        (∑' k : ℤ, deriv (fun z : ℝ => heatKernel p.1 z) (y - p.2 + 2 * (k : ℝ))) +
        (∑' k : ℤ, deriv (fun z : ℝ => heatKernel p.1 z) (y + p.2 + 2 * (k : ℝ))) := by
    funext p; rfl
  rw [hfun]
  apply ContinuousOn.add
  · refine continuousOn_tsum (fun k => ?_) hsummable (fun k p hp => ?_)
    · have hc : ContinuousOn
          (fun p : ℝ × ℝ => deriv (fun z => heatKernel p.1 z) ((-1) * p.2 + (y + 2 * (k:ℝ))))
          (Set.Icc τ₀ T ×ˢ Set.univ) := term_cont (-1) (y + 2 * (k:ℝ)) hτ₀
      have hmono := hc.mono
        (fun p (hp : p ∈ Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1) => ⟨hp.1, Set.mem_univ _⟩)
      refine (hmono : ContinuousOn _ (Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1)).congr ?_
      intro p hp
      simp only
      rw [show y - p.2 + 2 * (k:ℝ) = (-1) * p.2 + (y + 2 * (k:ℝ)) by ring]
    · have hb := win_bound hτ₀ y hy hM0 hMbd (-1) (by norm_num) k p hp
      have he : (-1) * p.2 + y + 2 * (k:ℝ) = y - p.2 + 2 * (k:ℝ) := by ring
      rw [he] at hb; exact hb
  · refine continuousOn_tsum (fun k => ?_) hsummable (fun k p hp => ?_)
    · have hc : ContinuousOn
          (fun p : ℝ × ℝ => deriv (fun z => heatKernel p.1 z) (1 * p.2 + (y + 2 * (k:ℝ))))
          (Set.Icc τ₀ T ×ˢ Set.univ) := term_cont 1 (y + 2 * (k:ℝ)) hτ₀
      have hmono := hc.mono
        (fun p (hp : p ∈ Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1) => ⟨hp.1, Set.mem_univ _⟩)
      refine (hmono : ContinuousOn _ (Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1)).congr ?_
      intro p hp
      simp only
      rw [show y + p.2 + 2 * (k:ℝ) = 1 * p.2 + (y + 2 * (k:ℝ)) by ring]
    · have hb := win_bound hτ₀ y hy hM0 hMbd 1 (by norm_num) k p hp
      have he : 1 * p.2 + y + 2 * (k:ℝ) = y + p.2 + 2 * (k:ℝ) := by ring
      rw [he] at hb; exact hb
end Chemotaxis.Paper2.IntervalChiNegKernelContinuity
end
end

section
open Chemotaxis.PDE
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainPoint)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator intervalConjugateKernelOperator_abs_le)
open Chemotaxis.IntervalConjugateKernelJointMeas (intervalConjugateKernelOperator_eq_neg_derivSeries_integral)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open MeasureTheory
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegKernelContinuity
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem derivSeries_abs_le {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) {M : ℝ} (hM0 : 0 ≤ M)
    (hMbd : ∀ τ ∈ Set.Icc τ₀ T,
      heatGradPointwiseBound τ * Real.exp (2 ^ 2 / (4 * (2 * τ))) ≤ M)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc τ₀ T ×ˢ Set.Icc (0 : ℝ) 1) :
    |intervalNeumannFullKernelDerivSeries p.1 y p.2|
      ≤ (∑' k : ℤ, M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T))))
        + (∑' k : ℤ, M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T)))) := by
  have hsummable : Summable
      (fun k : ℤ => M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T)))) :=
    (latticeExpSummable (by linarith [hp.1.2, hp.1.1, hτ₀] : (0:ℝ) < 4 * T) 0).mul_left M
  have hfun : intervalNeumannFullKernelDerivSeries p.1 y p.2
      = (∑' k : ℤ, deriv (fun z : ℝ => heatKernel p.1 z) (y - p.2 + 2 * (k : ℝ))) +
        (∑' k : ℤ, deriv (fun z : ℝ => heatKernel p.1 z) (y + p.2 + 2 * (k : ℝ))) := rfl
  rw [hfun]
  have hbnd1 : ∀ k : ℤ, ‖deriv (fun z : ℝ => heatKernel p.1 z) (y - p.2 + 2 * (k:ℝ))‖
      ≤ M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T))) := by
    intro k
    have hb := win_bound hτ₀ y hy hM0 hMbd (-1) (by norm_num) k p hp
    rwa [show (-1) * p.2 + y + 2 * (k:ℝ) = y - p.2 + 2 * (k:ℝ) by ring] at hb
  have hbnd2 : ∀ k : ℤ, ‖deriv (fun z : ℝ => heatKernel p.1 z) (y + p.2 + 2 * (k:ℝ))‖
      ≤ M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T))) := by
    intro k
    have hb := win_bound hτ₀ y hy hM0 hMbd 1 (by norm_num) k p hp
    rwa [show 1 * p.2 + y + 2 * (k:ℝ) = y + p.2 + 2 * (k:ℝ) by ring] at hb
  have hns1 : Summable
      (fun k : ℤ => ‖deriv (fun z : ℝ => heatKernel p.1 z) (y - p.2 + 2*(k:ℝ))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbnd1 hsummable
  have hns2 : Summable
      (fun k : ℤ => ‖deriv (fun z : ℝ => heatKernel p.1 z) (y + p.2 + 2*(k:ℝ))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbnd2 hsummable
  rw [← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_tsum_le_tsum_norm hns1).trans (Summable.tsum_le_tsum hbnd1 hns1 hsummable)
  · exact (norm_tsum_le_tsum_norm hns2).trans (Summable.tsum_le_tsum hbnd2 hns2 hsummable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem kernelOp_jointCont {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) (hτ₀T : τ₀ ≤ T)
    {Q : ℝ → ℝ} {CQ : ℝ} (hQ_int : Integrable Q (intervalMeasure 1))
    (hQ_bound : ∀ y, |Q y| ≤ CQ) :
    ContinuousOn (fun p : ℝ × ℝ => intervalConjugateKernelOperator p.1 Q p.2)
      (Set.Icc τ₀ T ×ˢ Set.Icc 0 1) := by
  have : IsFiniteMeasure (intervalMeasure 1) :=
    ⟨Chemotaxis.IntervalDomain.intervalMeasure_univ_lt_top 1⟩
  obtain ⟨M, hM0, hMbd⟩ := pref_bound (T := T) hτ₀
  have hCQ : 0 ≤ CQ := le_trans (abs_nonneg (Q 0)) (hQ_bound 0)
  set B : ℝ := (∑' k : ℤ, M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T))))
    + (∑' k : ℤ, M * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (4 * T)))) with hBdef
  have hrepr : (fun p : ℝ × ℝ => intervalConjugateKernelOperator p.1 Q p.2)
      = fun p : ℝ × ℝ =>
        -∫ y, intervalNeumannFullKernelDerivSeries p.1 y p.2 * Q y ∂(intervalMeasure 1) := by
    funext p
    exact intervalConjugateKernelOperator_eq_neg_derivSeries_integral p.1 Q p.2
  rw [hrepr]
  apply ContinuousOn.neg
  apply continuousOn_of_dominated (bound := fun _ : ℝ => B * CQ)
  · intro p hp
    have hm : Measurable (fun y : ℝ => intervalNeumannFullKernelDerivSeries p.1 y p.2) :=
      (intervalNeumannFullKernelDerivSeries_joint_measurable).comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    exact hm.aestronglyMeasurable.mul hQ_int.aestronglyMeasurable
  · intro p hp
    change ∀ᵐ y ∂(volume.restrict (Set.Icc (0:ℝ) 1)), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun y hy => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hDS := derivSeries_abs_le hτ₀ hM0 hMbd y hy p hp
    have hBnn : 0 ≤ B := by
      rw [hBdef]; refine add_nonneg ?_ ?_ <;>
        exact tsum_nonneg (fun k => mul_nonneg hM0 (Real.exp_pos _).le)
    exact mul_le_mul hDS (hQ_bound y) (abs_nonneg _) hBnn
  · exact integrable_const _
  · change ∀ᵐ y ∂(intervalMeasure 1), ContinuousOn (fun p : ℝ × ℝ =>
        intervalNeumannFullKernelDerivSeries p.1 y p.2 * Q y) (Set.Icc τ₀ T ×ˢ Set.Icc 0 1)
    rw [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet,
      MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun y hy => ?_
    exact (derivSeries_jointCont hτ₀ hτ₀T y hy).mul continuousOn_const
end Chemotaxis.Paper2.IntervalChiNegKernelContinuity
end
end


