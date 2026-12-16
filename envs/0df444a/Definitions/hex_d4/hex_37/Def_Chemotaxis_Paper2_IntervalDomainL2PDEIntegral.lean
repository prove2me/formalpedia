-- Prove2me | Definitions.hex_d4.hex_37.Def_Chemotaxis_Paper2_IntervalDomainL2PDEIntegral
-- name    : Chemotaxis_Paper2_IntervalDomainL2PDEIntegral
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:18.455716+00:00
-- url     : https://prove2.me/theorems/d4378878-434c-5543-8eeb-fa2a11416768
-- title:
--   Boundary regularity of the chemotactic flux quotient and integrability of its divergence on the unit interval
-- statement:
--   Let $\beta\ge0$ be the exponent in the chemotactic flux and let $(u,v)$ be a positive classical solution of the chemotaxis system on $[0,1]$ with horizon $T>0$ and homogeneous Neumann conditions. In particular, for every $t\in(0,T)$ the slices $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on the closed interval $[0,1]$ and $v\ge0$. For a profile $f$ on $[0,1]$ write $\tilde f$ for its extension by zero to $\mathbb R$, and write $D_I\tilde v$ for the derivative of $\tilde v$ taken relative to $[0,1]$, which is one sided at the endpoints. No new objects are defined in this bundle. Two auxiliary facts are stated.
--
--   For every $t\in(0,T)$ the closed interval flux quotient
--   $$
--   Q_t(y)=\frac{\tilde u(t,y)\,D_I\tilde v(t,y)}{\bigl(1+\tilde v(t,y)\bigr)^{\beta}},\qquad y\in[0,1],
--   $$
--   is continuously differentiable on $[0,1]$.
--
--   For every $t\in(0,T)$, the divergence of the chemotactic flux, namely the function
--   $$
--   x\longmapsto\frac{d}{dx}\Bigl(\frac{\tilde u(t,x)\,\tilde v_x(t,x)}{(1+\tilde v(t,x))^{\beta}}\Bigr)
--   $$
--   formed with the ordinary derivative, extended by zero outside $[0,1]$, is interval integrable over $[0,1]$ with respect to Lebesgue measure.
--
--   The first fact gives regularity of the flux quotient up to the boundary, and the second makes the chemotactic divergence an integrable term over the whole interval for a positive classical solution.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2PDEIntegral.lean, lines 71-189, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- **`C¹`-up-to-boundary of the chemotaxis flux quotient.**  With `lift u`,
`lift v` both `C²` on `[0,1]` (conjunct (7)) and `1+lift v ≥ 1 > 0` (`v ≥ 0`), the
quotient `q̃ = (lift u)·(derivWithin (lift v) [0,1])/(1+lift v)^β` — the
closed-`[0,1]` version of the chemotaxis flux — is `C¹` on `[0,1]`.  The numerator
is a product of `C¹` factors (`lift u`, and `derivWithin (lift v) [0,1]` which is
`C¹` since `lift v` is `C²`), and the denominator is `C¹` and nonzero
(`z ↦ z^β` is `C^∞` away from `0`, composed with the positive `C²` base
`1+lift v`). -/
theorem intervalDomainChemotaxisQuotient_contDiffOn_one_of_regularity
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 1
      (fun y => intervalDomainLift (u t) y *
        derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) y /
        (1 + intervalDomainLift (v t) y) ^ params.β) (Set.Icc (0 : ℝ) 1) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hu2 : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hv2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.1
  -- Numerator: `lift u · derivWithin (lift v) Icc`, a product of `C¹` factors.
  have hu1 : ContDiffOn ℝ 1 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    hu2.of_le (by norm_num)
  have hdv1 : ContDiffOn ℝ 1
      (derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    hv2.derivWithin huniq (by norm_num)
  have hnum : ContDiffOn ℝ 1
      (fun y => intervalDomainLift (u t) y *
        derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) y) (Set.Icc (0 : ℝ) 1) :=
    hu1.mul hdv1
  -- Positivity of the denominator base `1 + lift v ≥ 1`.
  have hbase_pos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + intervalDomainLift (v t) y := by
    intro y hy
    have hvnn : 0 ≤ intervalDomainLift (v t) y := by
      have : intervalDomainLift (v t) y = v t ⟨y, hy⟩ := by simp [intervalDomainLift, hy]
      rw [this]; exact hsol.v_nonneg ht0 htT
    linarith
  -- Denominator base is `C¹`.
  have hbase1 : ContDiffOn ℝ 1 (fun y => 1 + intervalDomainLift (v t) y)
      (Set.Icc (0 : ℝ) 1) := contDiffOn_const.add (hv2.of_le (by norm_num))
  -- `z ↦ z^β` is `C¹` on `Ioi 0`.
  have hrpow : ContDiffOn ℝ 1 (fun z : ℝ => z ^ params.β) (Set.Ioi (0 : ℝ)) :=
    fun z hz => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hz)).contDiffWithinAt
  -- Denominator `(1+lift v)^β` is `C¹` (composition).
  have hden : ContDiffOn ℝ 1 (fun y => (1 + intervalDomainLift (v t) y) ^ params.β)
      (Set.Icc (0 : ℝ) 1) :=
    hrpow.comp hbase1 (fun y hy => hbase_pos y hy)
  have hden_ne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ params.β ≠ 0 :=
    fun y hy => ne_of_gt (Real.rpow_pos_of_pos (hbase_pos y hy) _)
  exact hnum.div hden hden_ne
/-- **The chemotaxis flux divergence is interval-integrable**, from closed-`C²`
regularity of `u, v` and `v ≥ 0`.  Mirrors the diffusion-term argument: on the
interior the divergence `∂ₓ` of the chemotaxis flux equals the ordinary derivative
of the flux quotient `q`, which agrees on the open interior with the closed
version `q̃` (the two differ only in `deriv (lift v)` vs `derivWithin (lift v)
[0,1]`, equal on the interior); `q̃` is `C¹` up to the boundary, so `derivWithin q̃
[0,1]` is continuous on `[0,1]`, and the divergence agrees with it a.e. on
`Ioc 0 1`. -/
theorem intervalDomainLift_chemDiv_intervalIntegrable_of_regularity
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (intervalDomain.chemotaxisDiv params (u t) (v t)))
      volume 0 1 := by
  classical
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  -- The closed flux quotient `q̃` and its `C¹` regularity.
  set qt : ℝ → ℝ := fun y => intervalDomainLift (u t) y *
    derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) y /
    (1 + intervalDomainLift (v t) y) ^ params.β with hqt_def
  have hqt : ContDiffOn ℝ 1 qt (Set.Icc (0 : ℝ) 1) :=
    intervalDomainChemotaxisQuotient_contDiffOn_one_of_regularity hsol ht0 htT
  -- The interior flux quotient `q` (using ordinary `deriv (lift v)`).
  set q : ℝ → ℝ := fun y => intervalDomainLift (u t) y *
    deriv (intervalDomainLift (v t)) y /
    (1 + intervalDomainLift (v t) y) ^ params.β with hq_def
  -- `derivWithin q̃ [0,1]` is continuous on `[0,1]`.
  have hd_cont : ContinuousOn (derivWithin qt (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    hqt.continuousOn_derivWithin huniq (le_refl 1)
  have hd_int : IntervalIntegrable (derivWithin qt (Set.Icc (0 : ℝ) 1)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (zero_le_one)]
  -- On the interior, `deriv (lift v)` agrees with `derivWithin (lift v) [0,1]`,
  -- hence `q = q̃` there.
  have hIcc_nhds : ∀ z ∈ Set.Ioo (0 : ℝ) 1, Set.Icc (0 : ℝ) 1 ∈ 𝓝 z :=
    fun z hz => Icc_mem_nhds hz.1 hz.2
  have hqq : Set.EqOn q qt (Set.Ioo (0 : ℝ) 1) := by
    intro z hz
    have hvz : deriv (intervalDomainLift (v t)) z
        = derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) z :=
      (derivWithin_of_mem_nhds (hIcc_nhds z hz)).symm
    simp only [hq_def, hqt_def, hvz]
  -- a.e. equality of the lifted divergence with `derivWithin q̃ [0,1]` on `Ioc`.
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    have heq : {y : ℝ | ¬ y ≠ 1} = {(1 : ℝ)} := by ext y; simp
    rw [MeasureTheory.ae_iff, heq]; exact Real.volume_singleton
  refine hd_int.congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hne1] with y hyne hymem
  rw [Set.uIoc_of_le (zero_le_one)] at hymem
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  -- LHS: `lift chemDiv y = deriv q y`.
  have hLHS : intervalDomainLift (intervalDomain.chemotaxisDiv params (u t) (v t)) y
      = deriv q y := by
    simp only [intervalDomainLift, hyIcc, dif_pos]
    rfl
  -- `deriv q y = derivWithin q̃ [0,1] y` at the interior `y`.
  have hderiv : deriv q y = derivWithin qt (Set.Icc (0 : ℝ) 1) y := by
    have hev : q =ᶠ[𝓝 y] qt :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hyIoo) hqq
    rw [hev.deriv_eq, derivWithin_of_mem_nhds (hIcc_nhds y hyIoo)]
  rw [hLHS, hderiv]
end
end Chemotaxis.Paper2
end


