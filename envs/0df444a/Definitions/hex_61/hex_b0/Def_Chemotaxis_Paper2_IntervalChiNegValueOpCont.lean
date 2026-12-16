-- Prove2me | Definitions.hex_61.hex_b0.Def_Chemotaxis_Paper2_IntervalChiNegValueOpCont
-- name    : Chemotaxis_Paper2_IntervalChiNegValueOpCont
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:20:48.724051+00:00
-- url     : https://prove2.me/theorems/61b000c9-b0e8-578c-a70b-a5ee42520012
-- title:
--   Positive-time bounds and continuity of the Neumann heat kernel
-- statement:
--   Let $G_t$ be the Gaussian heat kernel on $\mathbb R$ and let $K_N$ be the full Neumann heat kernel on $[0,1]$. For all $a,c\in\mathbb R$ and $\tau_0>0$, the map $(t,x)\mapsto G_t(ax+c)$ is continuous on $[\tau_0,T]\times\mathbb R$. If $|a|\le 1$ and $|c|\le 1$, then for every $k\in\mathbb Z$ and $(t,x)\in[\tau_0,T]\times[0,1]$ one has
--   $$
--   |G_t(ax+c+2k)|\le \frac{e^{1/\tau_0}}{\sqrt{4\pi\tau_0}}\exp\!\left(-\frac{(2k)^2}{8T}\right).
--   $$
--   The uniform kernel majorant is defined by
--   $$
--   A(\tau_0,T)=2\sum_{k\in\mathbb Z}\frac{e^{1/\tau_0}}{\sqrt{4\pi\tau_0}}\exp\!\left(-\frac{(2k)^2}{8T}\right).
--   $$
--   The auxiliary facts include $A(\tau_0,T)\ge 0$ for $\tau_0>0$. If $0<\tau_0\le T$, then for each fixed $y\in[0,1]$ the kernel is continuous in $(t,x)$ on $[\tau_0,T]\times[0,1]$ and satisfies $K_N(t,x,y)\le A(\tau_0,T)$ there. The kernel is jointly measurable on $\mathbb R^3$.
--
--   These facts provide uniform control of the kernel values away from the initial time and joint measurability for parameter-dependent integration.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegValueOpCont.lean, lines 84-304, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_cf.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSDependentMeasurable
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
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure intervalSet)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel cosineCoeffs
  heatKernel_le_windowShift heatKernelWindowBound latticeExpSummable latticeGaussianSummable
  heatKernel_of_nonpos measurable_tsum_int_of_summable)
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegValueOpCont
/-- The shifted Gaussian `(t,x) ↦ heatKernel t (a·x + c)` is jointly continuous on
`[τ₀,T] × univ` (τ₀ > 0).  Value-side analogue of `term_cont`. -/
theorem valueTerm_cont (a c : ℝ) {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) :
    ContinuousOn (fun p : ℝ × ℝ => heatKernel p.1 (a * p.2 + c))
      (Set.Icc τ₀ T ×ˢ Set.univ) := by
  unfold heatKernel
  apply ContinuousOn.mul
  · apply ContinuousOn.div continuousOn_const
      (by apply Continuous.continuousOn; fun_prop)
    intro p hp; have h : 0 < p.1 := lt_of_lt_of_le hτ₀ hp.1.1
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  · apply ContinuousOn.rexp
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp; have h : 0 < p.1 := lt_of_lt_of_le hτ₀ hp.1.1; positivity
/-- The `[τ₀,T]×[0,1]`-uniform value-kernel term bound: with `|a·x + y| ≤ 2`
(the unit window), `heatKernel t (a·x+y+2k) ≤ Mval·exp(−(2k)²/(8T))` for a
`(t,x)`-free `Mval = (1/√(4πτ₀))·exp(1/τ₀)`.  Value analogue of `win_bound`. -/
theorem valueWin_bound {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) (c : ℝ) (hc : |c| ≤ 1)
    (a : ℝ) (ha : |a| ≤ 1) (k : ℤ) (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc τ₀ T ×ˢ Set.Icc (0 : ℝ) 1) :
    ‖heatKernel p.1 (a * p.2 + c + 2 * (k:ℝ))‖
      ≤ ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
          * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * T))) := by
  have hτpos : 0 < p.1 := lt_of_lt_of_le hτ₀ hp.1.1
  rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg hτpos _)]
  have hwin : |a * p.2 + c + 2 * (k:ℝ) - (0 + 2 * (k:ℝ))| ≤ 2 := by
    have h1 : |a * p.2| ≤ 1 := by
      rw [abs_mul]
      calc |a| * |p.2| ≤ 1 * |p.2| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        _ = |p.2| := one_mul _
        _ ≤ 1 := by rw [abs_of_nonneg hp.2.1]; exact hp.2.2
    calc |a * p.2 + c + 2 * (k:ℝ) - (0 + 2 * (k:ℝ))|
        = |a * p.2 + c| := by ring_nf
      _ ≤ |a * p.2| + |c| := abs_add_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hbd := heatKernel_le_windowShift hτpos 0 2 k hwin
  refine hbd.trans ?_
  unfold heatKernelWindowBound
  have hpref : (1 / Real.sqrt (4 * Real.pi * p.1)) * Real.exp (2 ^ 2 / (4 * p.1))
      ≤ (1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀) := by
    apply mul_le_mul
    · apply one_div_le_one_div_of_le (by positivity)
      apply Real.sqrt_le_sqrt; nlinarith [hp.1.1, Real.pi_pos]
    · apply Real.exp_le_exp.mpr
      rw [show (2:ℝ) ^ 2 / (4 * p.1) = 1 / p.1 by ring]
      exact one_div_le_one_div_of_le hτ₀ hp.1.1
    · exact (Real.exp_pos _).le
    · positivity
  have hgauss : Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * p.1)))
      ≤ Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * T))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [hp.1.2]
  calc (1 / Real.sqrt (4 * Real.pi * p.1)) * Real.exp (2 ^ 2 / (4 * p.1))
          * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * p.1)))
        ≤ ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
            * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * p.1))) :=
          mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
      _ ≤ ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
            * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * T))) :=
          mul_le_mul_of_nonneg_left hgauss (by positivity)
/-- The full value kernel `(t,x) ↦ K_full t x y` is jointly continuous on
`[τ₀,T]×[0,1]` (fixed `y∈[0,1]`).  Value analogue of `derivSeries_jointCont`:
`continuousOn_tsum` with per-term `valueTerm_cont` and majorant `valueWin_bound`. -/
theorem fullKernel_jointCont {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) (hτ₀T : τ₀ ≤ T) (y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => intervalNeumannFullKernel p.1 p.2 y)
      (Set.Icc τ₀ T ×ˢ Set.Icc 0 1) := by
  have hT : 0 < T := lt_of_lt_of_le hτ₀ hτ₀T
  have hcy : |(-y)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy.1]; exact hy.2
  have hcy' : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  have hsummable : Summable
      (fun k : ℤ => ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
        * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * T)))) :=
    (latticeExpSummable (by linarith : (0:ℝ) < 2 * T) 0).mul_left _
  have hfun : (fun p : ℝ × ℝ => intervalNeumannFullKernel p.1 p.2 y)
      = fun p : ℝ × ℝ =>
        (∑' k : ℤ, heatKernel p.1 (p.2 - y + 2 * (k:ℝ))) +
        (∑' k : ℤ, heatKernel p.1 (p.2 + y + 2 * (k:ℝ))) := by
    funext p
    rw [intervalNeumannFullKernel]
    by_cases hp1 : 0 < p.1
    · rw [Summable.tsum_add (latticeGaussianSummable hp1 (p.2 - y))
        (latticeGaussianSummable hp1 (p.2 + y))]
    · rw [not_lt] at hp1
      simp only [heatKernel_of_nonpos hp1, add_zero, tsum_zero]
  rw [hfun]
  apply ContinuousOn.add
  · refine continuousOn_tsum (fun k => ?_) hsummable (fun k p hp => ?_)
    · have hc := valueTerm_cont (T := T) 1 ((-y) + 2 * (k:ℝ)) hτ₀
      have hmono := hc.mono
        (fun p (hp : p ∈ Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1) => ⟨hp.1, Set.mem_univ _⟩)
      refine (hmono : ContinuousOn _ (Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1)).congr ?_
      intro p hp; simp only
      rw [show p.2 - y + 2 * (k:ℝ) = 1 * p.2 + ((-y) + 2 * (k:ℝ)) by ring]
    · have hb := valueWin_bound hτ₀ (-y) hcy 1 (by norm_num) k p hp
      have he : 1 * p.2 + (-y) + 2 * (k:ℝ) = p.2 - y + 2 * (k:ℝ) := by ring
      rw [he] at hb; exact hb
  · refine continuousOn_tsum (fun k => ?_) hsummable (fun k p hp => ?_)
    · have hc := valueTerm_cont (T := T) 1 (y + 2 * (k:ℝ)) hτ₀
      have hmono := hc.mono
        (fun p (hp : p ∈ Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1) => ⟨hp.1, Set.mem_univ _⟩)
      refine (hmono : ContinuousOn _ (Set.Icc τ₀ T ×ˢ Set.Icc (0:ℝ) 1)).congr ?_
      intro p hp; simp only
      rw [show p.2 + y + 2 * (k:ℝ) = 1 * p.2 + (y + 2 * (k:ℝ)) by ring]
    · have hb := valueWin_bound hτ₀ y hcy' 1 (by norm_num) k p hp
      have he : 1 * p.2 + y + 2 * (k:ℝ) = p.2 + y + 2 * (k:ℝ) := by ring
      rw [he] at hb; exact hb
/-- The box-uniform pointwise value-kernel majorant constant. -/
def valueKernelBound (τ₀ T : ℝ) : ℝ :=
  (∑' k : ℤ, ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
      * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * T))))
  + (∑' k : ℤ, ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
      * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * T))))
theorem valueKernelBound_nonneg {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) :
    0 ≤ valueKernelBound τ₀ T := by
  refine add_nonneg ?_ ?_ <;>
    exact tsum_nonneg (fun k => mul_nonneg (by positivity) (Real.exp_pos _).le)
/-- Box-uniform pointwise bound: `K_full(t,x,y) ≤ valueKernelBound` for
`(t,x)∈[τ₀,T]×[0,1]`, `y∈[0,1]`.  Termwise `valueWin_bound` on each lattice sum. -/
theorem fullKernel_le {τ₀ T : ℝ} (hτ₀ : 0 < τ₀) (hτ₀T : τ₀ ≤ T)
    {t x y : ℝ} (ht : t ∈ Set.Icc τ₀ T) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intervalNeumannFullKernel t x y ≤ valueKernelBound τ₀ T := by
  have htpos : 0 < t := lt_of_lt_of_le hτ₀ ht.1
  have hMaj : Summable
      (fun k : ℤ => ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
        * Real.exp (-(0 + 2 * (k:ℝ)) ^ 2 / (4 * (2 * T)))) :=
    (latticeExpSummable (by linarith [lt_of_lt_of_le hτ₀ hτ₀T] : (0:ℝ) < 2 * T) 0).mul_left _
  have hsplit : intervalNeumannFullKernel t x y
      = (∑' k : ℤ, heatKernel t (x - y + 2 * (k:ℝ)))
        + (∑' k : ℤ, heatKernel t (x + y + 2 * (k:ℝ))) := by
    rw [intervalNeumannFullKernel, Summable.tsum_add (latticeGaussianSummable htpos (x - y))
      (latticeGaussianSummable htpos (x + y))]
  have hpref_le : ∀ (k_ : ℤ) (z : ℝ), |z| ≤ 2 →
      heatKernel t (z + 2 * (k_ : ℝ)) ≤ ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
        * Real.exp (-(0 + 2 * (k_:ℝ)) ^ 2 / (4 * (2 * T))) := by
    intro k_ z hz
    have hbd := heatKernel_le_windowShift htpos 0 2 k_
      (by rw [show z + 2 * (k_:ℝ) - (0 + 2 * (k_:ℝ)) = z by ring]; exact hz)
    refine hbd.trans ?_
    unfold heatKernelWindowBound
    have hpref : (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (2 ^ 2 / (4 * t))
        ≤ (1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀) := by
      apply mul_le_mul
      · apply one_div_le_one_div_of_le (by positivity)
        apply Real.sqrt_le_sqrt; nlinarith [ht.1, Real.pi_pos]
      · apply Real.exp_le_exp.mpr
        rw [show (2:ℝ) ^ 2 / (4 * t) = 1 / t by ring]
        exact one_div_le_one_div_of_le hτ₀ ht.1
      · exact (Real.exp_pos _).le
      · positivity
    have hgauss : Real.exp (-(0 + 2 * (k_:ℝ)) ^ 2 / (4 * (2 * t)))
        ≤ Real.exp (-(0 + 2 * (k_:ℝ)) ^ 2 / (4 * (2 * T))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [ht.2]
    calc (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (2 ^ 2 / (4 * t))
            * Real.exp (-(0 + 2 * (k_:ℝ)) ^ 2 / (4 * (2 * t)))
          ≤ ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
              * Real.exp (-(0 + 2 * (k_:ℝ)) ^ 2 / (4 * (2 * t))) :=
            mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
        _ ≤ ((1 / Real.sqrt (4 * Real.pi * τ₀)) * Real.exp (1 / τ₀))
              * Real.exp (-(0 + 2 * (k_:ℝ)) ^ 2 / (4 * (2 * T))) :=
            mul_le_mul_of_nonneg_left hgauss (by positivity)
  rw [hsplit, valueKernelBound]
  apply add_le_add
  · refine Summable.tsum_le_tsum (fun k => ?_) (latticeGaussianSummable htpos (x - y)) hMaj
    have hz : |x - y| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have he : x - y + 2 * (k:ℝ) = (x - y) + 2 * (k:ℝ) := by ring
    rw [he]; exact hpref_le k (x - y) hz
  · refine Summable.tsum_le_tsum (fun k => ?_) (latticeGaussianSummable htpos (x + y)) hMaj
    have hz : |x + y| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have he : x + y + 2 * (k:ℝ) = (x + y) + 2 * (k:ℝ) := by ring
    rw [he]; exact hpref_le k (x + y) hz
/-- Joint measurability of `(q,y) ↦ K_full(q.1.1, q.2, y)` — value analogue of the
private `intervalNeumannFullKernel_joint_measurable`, built inline from
`measurable_tsum_int_of_summable`. -/
theorem fullKernel_joint_measurable :
    Measurable (fun q : (ℝ × ℝ) × ℝ =>
      intervalNeumannFullKernel q.1.1 q.1.2 q.2) := by
  set g : ℤ → (ℝ × ℝ) × ℝ → ℝ :=
    fun k q => heatKernel q.1.1 (q.1.2 - q.2 + 2 * (k:ℝ)) +
      heatKernel q.1.1 (q.1.2 + q.2 + 2 * (k:ℝ)) with hg_def
  have hg_meas : ∀ k, Measurable (g k) := by
    intro k
    change Measurable (fun q : (ℝ × ℝ) × ℝ =>
      heatKernel q.1.1 (q.1.2 - q.2 + 2 * (k:ℝ)) +
        heatKernel q.1.1 (q.1.2 + q.2 + 2 * (k:ℝ)))
    unfold heatKernel; fun_prop
  have hg_sum : ∀ q : (ℝ × ℝ) × ℝ, Summable (fun k : ℤ => g k q) := by
    intro q
    rcases lt_or_ge 0 q.1.1 with ht | ht
    · exact (latticeGaussianSummable ht (q.1.2 - q.2)).add
        (latticeGaussianSummable ht (q.1.2 + q.2))
    · have hzero : (fun k : ℤ => g k q) = fun _ : ℤ => (0:ℝ) := by
        funext k; simp [hg_def, heatKernel_of_nonpos ht]
      rw [hzero]; exact summable_zero
  have hmeas := measurable_tsum_int_of_summable hg_meas hg_sum
  have hfun : (fun q : (ℝ × ℝ) × ℝ => intervalNeumannFullKernel q.1.1 q.1.2 q.2)
      = fun q : (ℝ × ℝ) × ℝ => ∑' k : ℤ, g k q := by funext q; rfl
  rw [hfun]; exact hmeas
end Chemotaxis.Paper2.IntervalChiNegValueOpCont
end
end


