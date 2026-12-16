-- Prove2me | Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
-- name    : Chemotaxis_Paper2_IntervalConjugateDuhamelMap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:24.596527+00:00
-- url     : https://prove2.me/theorems/6a933c2b-2561-55c4-9dbf-87d12eb0bf27
-- title:
--   Conjugate Neumann flux operator and mild solution formulation
-- statement:
--   For $t>0$ and real $x,y$, the second-variable derivative of the full Neumann heat kernel is
--   $$
--   \partial_y K_N(t,x,y)=-\sum_{k\in\mathbb Z}G_t'(x-y+2k)+\sum_{k\in\mathbb Z}G_t'(x+y+2k).
--   $$
--   Its absolute value is bounded by the sum of the absolute values of the direct and reflected terms. For each $t>0$ and real $x$ it is continuous and integrable in $y$ on $[0,1]$, with absolute integral at most $C_\nabla t^{-1/2}$. The conjugate flux operator is defined for real $t,x$ by
--   $$
--   B_N(t)Q(x)=-\int_0^1\partial_y K_N(t,x,y)Q(y)\,dy.
--   $$
--   The Duhamel map is defined as the Neumann heat evolution of the zero-extended initial datum plus the reaction contribution and the conjugate chemotactic contribution $-\chi_0\int_0^t B_N(t-s)Q(u(s))(x)\,ds$. A mild solution is defined by equality with this map for every $0<t\le T$ and every $x\in[0,1]$. The auxiliary operator facts give evenness in $x$ about both endpoints for all $t,Q$ and zero endpoint derivatives with the convention of assigning zero at points of nondifferentiability. For $t>0$, spatially integrable $Q$ with $|Q(y)|\le C_Q$ for all real $y$ satisfies $|B_N(t)Q(x)|\le C_\nabla t^{-1/2}C_Q$ for every real $x$. The operator preserves subtraction whenever both kernel-weighted inputs are integrable. For $0<t\le T$, spatially integrable slices uniformly bounded in absolute value by $C_q\ge 0$ on $0<s\le T$ give a bound of $2C_\nabla C_q\sqrt t$ for the absolute time integral whenever the lagged integrand is interval-integrable. The difference estimate uses the corresponding uniform bound $D\ge 0$ for the flux difference, spatial integrability of the difference, and the required integrability of the weighted terms.
--
--   The definitions specify the conjugate-kernel fixed-point formulation on the Neumann interval. The auxiliary facts control the flux contribution and its differences and record the reflection symmetry at the boundary.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateDuhamelMap.lean, lines 38-504, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7d.hex_c5.Def_Chemotaxis_PDE_Interval_IntervalFullSemigroupNeumann
import Definitions.hex_92.hex_89.Def_Chemotaxis_PDE_Interval_IntervalGradDuhamelBound
import Definitions.hex_63.hex_d3.Def_Chemotaxis_Paper2_IntervalGradientDuhamelMap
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
open MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant)
/-- `∂ᵧ` of the full periodised Neumann kernel.  The direct image has the
opposite sign from the first-variable derivative; the reflected image has the
same sign. -/
theorem hasDerivAt_intervalNeumannFullKernel_snd {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun y : ℝ => intervalNeumannFullKernel t x y)
      (-(∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x - y + 2 * (k : ℝ)))
        + (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x + y + 2 * (k : ℝ)))) y := by
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1 : ℝ) y := by
    have hsimpa := (hasDerivAt_id y).neg
    exact hsimpa
  have hL0 : HasDerivAt
      (fun w : ℝ => ∑' k : ℤ, heatKernel t (w + x + 2 * (k : ℝ)))
      (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) ((-y) + x + 2 * (k : ℝ))) (-y) :=
    hasDerivAt_heatKernel_lattice_tsum ht x (-y)
  have hL : HasDerivAt
      (fun y : ℝ => ∑' k : ℤ, heatKernel t (x - y + 2 * (k : ℝ)))
      (-(∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x - y + 2 * (k : ℝ)))) y := by
    have hcomp := hL0.comp y hneg
    change HasDerivAt
        (fun y : ℝ => ∑' k : ℤ, heatKernel t ((-y) + x + 2 * (k : ℝ)))
        ((∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) ((-y) + x + 2 * (k : ℝ)))
          * (-1 : ℝ)) y at hcomp
    have hfun :
        (fun y : ℝ => ∑' k : ℤ, heatKernel t ((-y) + x + 2 * (k : ℝ)))
          = fun y : ℝ => ∑' k : ℤ, heatKernel t (x - y + 2 * (k : ℝ)) := by
      funext z
      refine tsum_congr (fun k => ?_)
      congr 1
      ring
    have hder :
        (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) ((-y) + x + 2 * (k : ℝ))) * (-1 : ℝ)
          = -(∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x - y + 2 * (k : ℝ))) := by
      have hsum :
          (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) ((-y) + x + 2 * (k : ℝ)))
            = ∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x - y + 2 * (k : ℝ)) := by
        refine tsum_congr (fun k => ?_)
        congr 1
        ring
      rw [hsum]
      ring
    rw [hfun] at hcomp
    simpa [hder] using hcomp
  have hR : HasDerivAt
      (fun y : ℝ => ∑' k : ℤ, heatKernel t (x + y + 2 * (k : ℝ)))
      (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x + y + 2 * (k : ℝ))) y := by
    have hbase := hasDerivAt_heatKernel_lattice_tsum ht x y
    have hfun :
        (fun y : ℝ => ∑' k : ℤ, heatKernel t (y + x + 2 * (k : ℝ)))
          = fun y : ℝ => ∑' k : ℤ, heatKernel t (x + y + 2 * (k : ℝ)) := by
      funext z
      refine tsum_congr (fun k => ?_)
      congr 1
      ring
    have hder :
        (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (y + x + 2 * (k : ℝ)))
          = ∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x + y + 2 * (k : ℝ)) := by
      refine tsum_congr (fun k => ?_)
      congr 1
      ring
    rw [hfun] at hbase
    simpa [hder] using hbase
  have hfun : (fun y : ℝ => intervalNeumannFullKernel t x y)
      = fun y => (∑' k : ℤ, heatKernel t (x - y + 2 * (k : ℝ)))
          + (∑' k : ℤ, heatKernel t (x + y + 2 * (k : ℝ))) := by
    funext y
    rw [intervalNeumannFullKernel]
    exact Summable.tsum_add (latticeGaussianSummable ht (x - y))
      (latticeGaussianSummable ht (x + y))
  rw [hfun]
  exact hL.add hR
/-- Pointwise absolute bound for `∂ᵧ K_full`, mirroring the first-variable
bound. -/
theorem abs_deriv_intervalNeumannFullKernel_snd_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |deriv (fun y : ℝ => intervalNeumannFullKernel t x y) y|
      ≤ ∑' k : ℤ, (|deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|
          + |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) := by
  rw [(hasDerivAt_intervalNeumannFullKernel_snd ht x y).deriv]
  have hsumA : Summable
      (fun k : ℤ => |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|) :=
    summable_abs_iff.mpr (latticeGaussianGradSummable ht (x - y))
  have hsumB : Summable
      (fun k : ℤ => |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) :=
    summable_abs_iff.mpr (latticeGaussianGradSummable ht (x + y))
  have hA : |∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|
      ≤ ∑' k : ℤ, |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))| := by
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm
        (f := fun k : ℤ => deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ)))
        (by simpa [Real.norm_eq_abs] using hsumA)
  have hB : |∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|
      ≤ ∑' k : ℤ, |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))| := by
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm
        (f := fun k : ℤ => deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ)))
        (by simpa [Real.norm_eq_abs] using hsumB)
  calc |-(∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ)))
          + (∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ)))|
      ≤ |∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|
          + |∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))| := by
        simpa [abs_neg] using
          abs_add_le (-(∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z)
            (x - y + 2 * (k : ℝ))))
            (∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ)))
    _ ≤ (∑' k : ℤ, |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
          + (∑' k : ℤ, |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) :=
        add_le_add hA hB
    _ = ∑' k : ℤ, (|deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|
          + |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) :=
        (Summable.tsum_add hsumA hsumB).symm
/-- Continuity of `y ↦ ∂ᵧ K_full(t,x,y)` on `[0,1]`. -/
theorem continuousOn_deriv_intervalNeumannFullKernel_snd {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousOn (fun y : ℝ => deriv (fun y : ℝ => intervalNeumannFullKernel t x y) y)
      (Set.Icc 0 1) := by
  have hcd := continuous_deriv_heatKernel ht
  have hfun : (fun y : ℝ => deriv (fun y : ℝ => intervalNeumannFullKernel t x y) y)
      = fun y : ℝ =>
          -(∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ)))
          + (∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))) := by
    funext y
    exact (hasDerivAt_intervalNeumannFullKernel_snd ht x y).deriv
  rw [hfun]
  refine ContinuousOn.add ?_ ?_
  · apply ContinuousOn.neg
    refine continuousOn_tsum (fun k => (hcd.comp (by fun_prop)).continuousOn)
      (summable_heatGradUnitBound ht x) (fun k y hy => ?_)
    rw [Real.norm_eq_abs]
    refine abs_deriv_heatKernel_le_unitShift ht x k ?_
    rw [show x - y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = -y by ring, abs_neg]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · refine continuousOn_tsum (fun k => (hcd.comp (by fun_prop)).continuousOn)
      (summable_heatGradUnitBound ht x) (fun k y hy => ?_)
    rw [Real.norm_eq_abs]
    refine abs_deriv_heatKernel_le_unitShift ht x k ?_
    rw [show x + y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = y by ring]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
/-- Interval-integrability of `∂ᵧ K_full(t,x,y)` on `[0,1]`. -/
theorem intervalIntegrable_deriv_intervalNeumannFullKernel_snd {t : ℝ}
    (ht : 0 < t) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => deriv (fun y : ℝ => intervalNeumannFullKernel t x y) y)
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact continuousOn_deriv_intervalNeumannFullKernel_snd ht x
/-- The same `L¹` mass bound for `∂ᵧK_full` as for `∂ₓK_full`. -/
theorem intervalNeumannFullKernel_deriv_snd_abs_interval_integral_le {t : ℝ}
    (ht : 0 < t) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, |deriv (fun y : ℝ => intervalNeumannFullKernel t x y) y|)
      ≤ heatGradientLinftyLinftyConstant * t ^ (-(1 / 2) : ℝ) := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hcd := continuous_deriv_heatKernel ht
  have hAcont : ∀ k : ℤ,
      Continuous (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|) :=
    fun k => (hcd.comp (by fun_prop)).abs
  have hBcont : ∀ k : ℤ,
      Continuous (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) :=
    fun k => (hcd.comp (by fun_prop)).abs
  have hAii : ∀ k : ℤ,
      IntervalIntegrable (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
        MeasureTheory.volume 0 1 := fun k => (hAcont k).intervalIntegrable 0 1
  have hBii : ∀ k : ℤ,
      IntervalIntegrable (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|)
        MeasureTheory.volume 0 1 := fun k => (hBcont k).intervalIntegrable 0 1
  set hk : ℤ → ℝ → ℝ := fun k y =>
    |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|
      + |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))| with hk_def
  have hk_nonneg : ∀ k y, 0 ≤ hk k y := fun k y => by rw [hk_def]; positivity
  have hu2 : Summable (fun k : ℤ => 2 * heatGradUnitBound t x k) :=
    (summable_heatGradUnitBound ht x).mul_left 2
  have hk_bound : ∀ (k : ℤ) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
      ‖hk k y‖ ≤ 2 * heatGradUnitBound t x k := by
    intro k y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg k y)]
    have h1 := abs_deriv_heatKernel_le_unitShift ht x k (w := x - y + 2 * (k : ℝ))
      (by rw [show x - y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = -y by ring, abs_neg]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have h2 := abs_deriv_heatKernel_le_unitShift ht x k (w := x + y + 2 * (k : ℝ))
      (by rw [show x + y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = y by ring]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [hk_def]
    linarith [h1, h2]
  have hDii : IntervalIntegrable (fun y : ℝ => ∑' k : ℤ, hk k y)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_tsum (fun k => ((hAcont k).add (hBcont k)).continuousOn) hu2 hk_bound
  have hmono : (∫ y in (0 : ℝ)..1, |deriv (fun y : ℝ => intervalNeumannFullKernel t x y) y|)
      ≤ ∫ y in (0 : ℝ)..1, ∑' k : ℤ, hk k y := by
    refine intervalIntegral.integral_mono_on h01
      (intervalIntegrable_deriv_intervalNeumannFullKernel_snd ht x).abs hDii
      (fun y _ => ?_)
    rw [hk_def]
    exact abs_deriv_intervalNeumannFullKernel_snd_le ht x y
  refine hmono.trans (le_of_eq ?_)
  have hμint : ∀ k : ℤ, Integrable (hk k)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    rw [hk_def]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp ((hAii k).add (hBii k))
  have heq : ∀ k : ℤ,
      (∫ y, ‖hk k y‖ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
        = (∫ y in (0 : ℝ)..1,
              |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
            + (∫ y in (0 : ℝ)..1,
              |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) := by
    intro k
    have e1 : (∫ y, ‖hk k y‖ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
        = ∫ y in (0 : ℝ)..1, hk k y := by
      rw [intervalIntegral.integral_of_le h01]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun y => Real.norm_of_nonneg (hk_nonneg k y))
    rw [e1]
    exact intervalIntegral.integral_add (hAii k) (hBii k)
  have hμsum : Summable
      (fun k : ℤ => ∫ y, ‖hk k y‖ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (summable_cell_heatGrad_interval_integral ht x).congr (fun k => (heq k).symm)
  have key := integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := hk) hμint hμsum
  calc (∫ y in (0 : ℝ)..1, ∑' k : ℤ, hk k y)
      = ∫ y, (∑' k : ℤ, hk k y)
          ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        intervalIntegral.integral_of_le h01
    _ = ∑' k : ℤ, ∫ y, hk k y
          ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := key.symm
    _ = ∑' k : ℤ,
          ((∫ y in (0 : ℝ)..1,
              |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
            + (∫ y in (0 : ℝ)..1,
              |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|)) := by
        refine tsum_congr (fun k => ?_)
        rw [← intervalIntegral.integral_of_le h01]
        exact intervalIntegral.integral_add (hAii k) (hBii k)
    _ = heatGradientLinftyLinftyConstant * t ^ (-(1 / 2) : ℝ) :=
        Chemotaxis.tsum_cell_heatGrad_abs_integral_eq ht x
end Chemotaxis.IntervalNeumannFullKernel
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
/-- The conjugate-kernel chemotaxis operator
`B_N(t)Q(x) = -∫₀¹ ∂ᵧK_N(t,x,y)Q(y)dy`. -/
def intervalConjugateKernelOperator (t : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ y, deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * Q y
      ∂ intervalMeasure 1
/-- The B-form Picard map.  Compared with `intervalGradientDuhamelMap`, only the
chemotaxis leg changes: `∂ₓS(t-s)Q` is replaced by `B_N(t-s)Q`. -/
def intervalConjugateDuhamelMap (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (x : intervalDomainPoint) : ℝ :=
  intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
    + (-p.χ₀) * (∫ s in (0:ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxLifted p (u s)) x.1)
    + ∫ s in (0:ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1
/-- The corresponding fixed-point predicate. -/
def IntervalConjugateMildSolution (p : CM2Params) (T : ℝ)
    (u₀ : intervalDomainPoint → ℝ) (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    u t x = intervalConjugateDuhamelMap p u₀ u t x
theorem intervalConjugateKernelOperator_even_zero (t : ℝ) (Q : ℝ → ℝ) (x : ℝ) :
    intervalConjugateKernelOperator t Q (-x) = intervalConjugateKernelOperator t Q x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    have hfun : (fun y' : ℝ => intervalNeumannFullKernel t (-x) y')
        = fun y' : ℝ => intervalNeumannFullKernel t x y' := by
      funext y'
      exact intervalNeumannFullKernel_even_zero t x y'
    rw [hfun]
theorem intervalConjugateKernelOperator_even_one (t : ℝ) (Q : ℝ → ℝ) (x : ℝ) :
    intervalConjugateKernelOperator t Q (2 - x) = intervalConjugateKernelOperator t Q x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    have hfun : (fun y' : ℝ => intervalNeumannFullKernel t (2 - x) y')
        = fun y' : ℝ => intervalNeumannFullKernel t x y' := by
      funext y'
      exact intervalNeumannFullKernel_even_one t x y'
    rw [hfun]
theorem intervalConjugateKernelOperator_deriv_at_zero_eq_zero
    (t : ℝ) (Q : ℝ → ℝ) :
    deriv (fun z : ℝ => intervalConjugateKernelOperator t Q z) 0 = 0 := by
  refine Chemotaxis.deriv_eq_zero_of_even_about (c := 0) (fun x => ?_)
  rw [show (2 * (0 : ℝ) - x) = -x by ring]
  exact intervalConjugateKernelOperator_even_zero t Q x
theorem intervalConjugateKernelOperator_deriv_at_one_eq_zero
    (t : ℝ) (Q : ℝ → ℝ) :
    deriv (fun z : ℝ => intervalConjugateKernelOperator t Q z) 1 = 0 := by
  refine Chemotaxis.deriv_eq_zero_of_even_about (c := 1) (fun x => ?_)
  rw [show (2 * (1 : ℝ) - x) = 2 - x by ring]
  exact intervalConjugateKernelOperator_even_one t Q x
theorem intervalConjugateKernelOperator_abs_le {t : ℝ} (ht : 0 < t)
    {Q : ℝ → ℝ} (hQ_int : Integrable Q (intervalMeasure 1))
    {CQ : ℝ} (hQ : ∀ y, |Q y| ≤ CQ) (x : ℝ) :
    |intervalConjugateKernelOperator t Q x|
      ≤ heatGradientLinftyLinftyConstant * t ^ (-(1 / 2) : ℝ) * CQ := by
  have hCQ : 0 ≤ CQ := le_trans (abs_nonneg (Q 0)) (hQ 0)
  have hKint : Integrable
      (fun y : ℝ => deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y)
      (intervalMeasure 1) := by
    simp only [intervalMeasure, intervalSet]
    exact (continuousOn_deriv_intervalNeumannFullKernel_snd ht x).integrableOn_Icc
  have hbdd : ∀ᵐ y ∂(intervalMeasure 1), ‖Q y‖ ≤ CQ :=
    Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hQ y
  have hprod_int : Integrable
      (fun y : ℝ => deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * Q y)
      (intervalMeasure 1) := hKint.mul_bdd hQ_int.aestronglyMeasurable hbdd
  have hint_le :
      (∫ y, |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y| ∂(intervalMeasure 1))
        ≤ heatGradientLinftyLinftyConstant * t ^ (-(1 / 2) : ℝ) := by
    have hcv :
        (∫ y, |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y|
            ∂(intervalMeasure 1))
          = ∫ y in (0 : ℝ)..1,
              |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y| := by
      simp only [intervalMeasure, intervalSet]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hcv]
    exact intervalNeumannFullKernel_deriv_snd_abs_interval_integral_le ht x
  unfold intervalConjugateKernelOperator
  rw [abs_neg]
  calc |∫ y, deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * Q y
        ∂(intervalMeasure 1)|
      ≤ ∫ y, ‖deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * Q y‖
          ∂(intervalMeasure 1) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y| * CQ
          ∂(intervalMeasure 1) := by
        refine MeasureTheory.integral_mono hprod_int.norm (hKint.abs.mul_const CQ) (fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hQ y) (abs_nonneg _)
    _ = (∫ y, |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y|
          ∂(intervalMeasure 1)) * CQ := by
        rw [MeasureTheory.integral_mul_const]
    _ ≤ (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2) : ℝ)) * CQ :=
        mul_le_mul_of_nonneg_right hint_le hCQ
    _ = heatGradientLinftyLinftyConstant * t ^ (-(1 / 2) : ℝ) * CQ := by ring
theorem conjugateDuhamel_sup_bound
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) {q : ℝ → ℝ → ℝ}
    (hq_int : ∀ s, 0 < s → s ≤ T → Integrable (q s) (intervalMeasure 1))
    {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hq_sup : ∀ s, 0 < s → s ≤ T → ∀ y, |q s y| ≤ Cq) (x : ℝ)
    (hB_int : IntervalIntegrable
      (fun s : ℝ => intervalConjugateKernelOperator (t - s) (q s) x) volume 0 t) :
    |∫ s in (0:ℝ)..t, intervalConjugateKernelOperator (t - s) (q s) x|
      ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * Cq := by
  set Cg := heatGradientLinftyLinftyConstant with hCgdef
  have hCgnn : 0 ≤ Cg := heatGradientLinftyLinftyConstant_nonneg
  have hptw : ∀ s, 0 < s → s < t →
      |intervalConjugateKernelOperator (t - s) (q s) x|
        ≤ Cg * Cq * (t - s) ^ (-(1/2) : ℝ) := by
    intro s hs0 hst
    have hsT : s ≤ T := hst.le.trans htT
    have hts : 0 < t - s := sub_pos.mpr hst
    have h := intervalConjugateKernelOperator_abs_le hts
      (hq_int s hs0 hsT) (hq_sup s hs0 hsT) x
    calc |intervalConjugateKernelOperator (t - s) (q s) x|
        ≤ Cg * (t - s) ^ (-(1 / 2) : ℝ) * Cq := by simpa [Cg] using h
      _ = Cg * Cq * (t - s) ^ (-(1 / 2) : ℝ) := by ring
  have hdom_int : IntervalIntegrable
      (fun s : ℝ => Cg * Cq * (t - s) ^ (-(1/2) : ℝ)) volume 0 t :=
    ((Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul
      (Cg * Cq))
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hae : (fun s : ℝ => |intervalConjugateKernelOperator (t - s) (q s) x|)
      ≤ᵐ[volume.restrict (Set.Icc 0 t)]
      (fun s : ℝ => Cg * Cq * (t - s) ^ (-(1/2) : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hne, hne0] with s hs_ne hs_ne0 hs_mem
    exact hptw s (lt_of_le_of_ne hs_mem.1 (Ne.symm hs_ne0))
      (lt_of_le_of_ne hs_mem.2 hs_ne)
  calc |∫ s in (0:ℝ)..t, intervalConjugateKernelOperator (t - s) (q s) x|
      ≤ ∫ s in (0:ℝ)..t, |intervalConjugateKernelOperator (t - s) (q s) x| :=
        intervalIntegral.abs_integral_le_integral_abs ht.le
    _ ≤ ∫ s in (0:ℝ)..t, Cg * Cq * (t - s) ^ (-(1/2) : ℝ) :=
        intervalIntegral.integral_mono_ae_restrict ht.le hB_int.abs hdom_int hae
    _ = Cg * Cq * (2 * Real.sqrt t) := by
        rw [intervalIntegral.integral_const_mul,
          Chemotaxis.IntervalGradDuhamelBound.integral_sub_rpow_neg_half ht.le]
    _ ≤ Cg * (2 * Real.sqrt T) * Cq := by
        have hsqrt : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt htT
        nlinarith [hCgnn, hCq, Real.sqrt_nonneg t, Real.sqrt_nonneg T, hsqrt,
          mul_nonneg hCgnn hCq]
theorem intervalConjugateKernelOperator_sub {τ x : ℝ} {f g : ℝ → ℝ}
    (hf : Integrable
      (fun y => deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y * f y)
      (intervalMeasure 1))
    (hg : Integrable
      (fun y => deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y * g y)
      (intervalMeasure 1)) :
    intervalConjugateKernelOperator τ (fun y => f y - g y) x
      = intervalConjugateKernelOperator τ f x - intervalConjugateKernelOperator τ g x := by
  unfold intervalConjugateKernelOperator
  have hpt : (fun y => deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y * (f y - g y))
      = (fun y => deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y * f y
          - deriv (fun y' : ℝ => intervalNeumannFullKernel τ x y') y * g y) := by
    funext y
    ring
  rw [hpt, MeasureTheory.integral_sub hf hg]
  ring
theorem conjugateDuhamel_diff_sup_bound
    {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) {q₁ q₂ : ℝ → ℝ → ℝ}
    {D : ℝ} (hD : 0 ≤ D)
    (hq_diff : ∀ s, 0 < s → s ≤ T → ∀ y, |q₁ s y - q₂ s y| ≤ D)
    (hq_int_diff : ∀ s, 0 < s → s ≤ T →
      Integrable (fun y => q₁ s y - q₂ s y) (intervalMeasure 1))
    (x : ℝ)
    (hKq₁ : ∀ s, 0 < s → s ≤ T → Integrable
      (fun y => deriv (fun y' : ℝ => intervalNeumannFullKernel (t - s) x y') y * q₁ s y)
      (intervalMeasure 1))
    (hKq₂ : ∀ s, 0 < s → s ≤ T → Integrable
      (fun y => deriv (fun y' : ℝ => intervalNeumannFullKernel (t - s) x y') y * q₂ s y)
      (intervalMeasure 1))
    (hB_int : IntervalIntegrable
      (fun s : ℝ => intervalConjugateKernelOperator (t - s) (fun y => q₁ s y - q₂ s y) x)
      volume 0 t) :
    |∫ s in (0:ℝ)..t,
        (intervalConjugateKernelOperator (t - s) (q₁ s) x
          - intervalConjugateKernelOperator (t - s) (q₂ s) x)|
      ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * D := by
  have hcongr : ∀ᵐ s : ℝ ∂volume, s ∈ Set.uIoc 0 t →
      (intervalConjugateKernelOperator (t - s) (q₁ s) x
        - intervalConjugateKernelOperator (t - s) (q₂ s) x)
      = intervalConjugateKernelOperator (t - s) (fun y => q₁ s y - q₂ s y) x := by
    refine Filter.Eventually.of_forall (fun s hs => ?_)
    have hs' : s ∈ Set.Ioc 0 t := by
      rwa [Set.uIoc_of_le ht.le] at hs
    have hs0 : 0 < s := hs'.1
    have hsT : s ≤ T := hs'.2.trans htT
    rw [intervalConjugateKernelOperator_sub (hKq₁ s hs0 hsT) (hKq₂ s hs0 hsT)]
  rw [intervalIntegral.integral_congr_ae hcongr]
  exact conjugateDuhamel_sup_bound ht htT hq_int_diff hD hq_diff x hB_int
end Chemotaxis.IntervalConjugateDuhamelMap
end
end


