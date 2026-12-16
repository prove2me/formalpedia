-- Prove2me | Definitions.hex_f1.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyInequality
-- name    : Chemotaxis_Paper2_IntervalDomainL2UEnergyInequality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:14.733287+00:00
-- url     : https://prove2.me/theorems/f1b97dbc-3985-578e-b4dd-d0a9f3b4328a
-- title:
--   Time differentiation of the density energy and Neumann source estimates
-- statement:
--   For density fields $u$ and $U$ on $[0,1]$, let $w$ be the zero extension of $u-U$. The squared difference $w(t,x)^2$ and its time derivative field $2w(t,x)\partial_t w(t,x)$ are the two integrands associated with the density energy. For a classical solution pair, the latter is the pointwise time derivative at every $x\in(0,1)$ and every time in a ball $(\tau-\delta,\tau+\delta)\subset(0,T)$ contained in the common interior time interval. If a single integrable spatial envelope dominates the absolute value of this field uniformly on the ball, then
--   $$
--   E_u(t)=\int_0^1 w(t,x)^2\,dx,\qquad E_u'(\tau)=\int_0^1 2w(\tau,x)\partial_t w(\tau,x)\,dx.
--   $$
--   Joint continuity of the derivative field on $[\tau-\delta,\tau+\delta]\times[0,1]$ is an alternative sufficient condition for the envelope and the same identity. An auxiliary fact places the even reflection of any continuous function on $[0,1]$ in $L^2((-1,1])$. At each interior time of a positive classical solution, the density is strictly positive on $[0,1]$ and the elliptic source $g=\nu u^\gamma$ is continuous and $C^2$ there. In the interior, $g'=\nu\gamma u^{\gamma-1}u_x$, and $g'$ tends to zero as $x\downarrow0$ and as $x\uparrow1$. These are the homogeneous Neumann limits of the source, not derivatives across the endpoints of the zero extension. The real parts of the differences of the source cosine coefficients of two classical solution slices are square summable. For each positive classical solution slice there is a constant $C$ such that
--   $$
--   |\widehat g_k|\le \frac{C}{(k\pi)^2}\qquad\text{for every integer }k\ge1.
--   $$
--   Under this decay condition the spatial derivative of the Neumann resolvent value series equals its differentiated series at every point of $[0,1]$. The value series represents the elliptic component on $(0,1)$, and the decay condition holds for every positive classical solution slice at an interior time.
--
--   These results identify the time derivative of the density energy and supply the source summability and resolvent gradient representation used in static Neumann estimates.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2UEnergyInequality.lean, lines 98-706, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b2.hex_d4.Def_Chemotaxis_PDE_Interval_IntervalCosineCoeffDecay
import Definitions.hex_36.hex_3e.Def_Chemotaxis_PDE_Interval_IntervalResolverGradientTransfer
import Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
import Definitions.hex_2b.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainL2EnergyInequality
import Definitions.hex_9d.hex_30.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergy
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
import Mathlib.Analysis.Real.Pi.Bounds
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
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.HeatKernelGradientEstimates Chemotaxis.CosineParsevalTransfer
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- The `u`-only L² difference energy written as a plain interval integral of the
lifted squared `u`-difference. -/
theorem intervalDomainL2UEnergy_eq_integral
    (u U : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainClassicalL2DifferenceEnergyU u U t
      = ∫ y in (0 : ℝ)..1,
          (intervalDomainLift (fun x => u t x - U t x) y) ^ 2 := by
  unfold intervalDomainClassicalL2DifferenceEnergyU intervalDomain
  change intervalDomainIntegral (fun x => (u t x - U t x) ^ 2) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr ?_
  intro y _
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simp [hy]
  · simp [hy]
/-- **The `u`-only time-derivative integrand of the energy.**  Per-`x`:
`(intervalDomainLift (u s − U s) y)²`. -/
def intervalDomainUEnergyIntegrand
    (u U : ℝ → intervalDomain.Point → ℝ) (s y : ℝ) : ℝ :=
  (intervalDomainLift (fun x => u s x - U s x) y) ^ 2
/-- The time-derivative field of the `u`-only energy integrand, in `(s,y)`. -/
def intervalDomainUEnergyIntegrandDeriv
    (u U : ℝ → intervalDomain.Point → ℝ) (s y : ℝ) : ℝ :=
  2 * (intervalDomainLift (fun x => u s x - U s x) y)
      * deriv (fun r => intervalDomainLift (fun x => u r x - U r x) y) s
/-- **(D1), discharged on the localization ball.**  For an interior spatial point
`y ∈ (0,1)` and every time `s` in a ball `Metric.ball τ δ ⊆ (0,T)`, the `u`-only
energy integrand `r ↦ intervalDomainUEnergyIntegrand … r y` has the stated time
derivative.  Uses the interior-time-differentiability conjunct `.2.2.2.1` together
with the square chain rule, lifted through `intervalDomainLift` on the interior
branch.  Mirrors `intervalDomainEnergyIntegrand_hasDerivAt_interior`. -/
theorem intervalDomainUEnergyIntegrand_hasDerivAt_interior
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomain.Point → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (min T₁ T₂)) :
    HasDerivAt
      (fun r => intervalDomainUEnergyIntegrand u₁ u₂ r y)
      (intervalDomainUEnergyIntegrandDeriv u₁ u₂ s y) s := by
  classical
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hxIoo : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hy
  have hlift_u : ∀ r : ℝ,
      intervalDomainLift (fun z => u₁ r z - u₂ r z) y = u₁ r x - u₂ r x := by
    intro r; simp [intervalDomainLift, hyIcc, hx]
  -- Pointwise time derivative of the squared difference at `s` (interior time).
  have hwsq := intervalDomain_difference_sq_hasDerivAt_time hsol₁ hsol₂ hxIoo hs
  -- Transport to the lifted integrand.
  have hfun_eq : (fun r => intervalDomainUEnergyIntegrand u₁ u₂ r y)
      = fun r => (u₁ r x - u₂ r x) ^ 2 := by
    funext r; simp [intervalDomainUEnergyIntegrand, hlift_u r]
  have hderiv_u :
      deriv (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) y) s
        = intervalDomain.timeDeriv u₁ s x - intervalDomain.timeDeriv u₂ s x := by
    have : (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) y)
        = fun r => u₁ r x - u₂ r x := by funext r; exact hlift_u r
    rw [this]
    exact (intervalDomain_difference_hasDerivAt_time hsol₁ hsol₂ hxIoo hs).deriv
  rw [hfun_eq]
  have hval : intervalDomainUEnergyIntegrandDeriv u₁ u₂ s y
      = 2 * (u₁ s x - u₂ s x) *
          (intervalDomain.timeDeriv u₁ s x - intervalDomain.timeDeriv u₂ s x) := by
    unfold intervalDomainUEnergyIntegrandDeriv
    rw [hlift_u s, hderiv_u]
  rw [hval]
  exact hwsq
/-- **Energy time-derivative identity (step i), modulo the (D2) envelope.**

Given an integrable dominating envelope `bound` for the `u`-only energy integrand's
time derivative, uniform over a localization ball `Metric.ball τ δ ⊆ (0,T)`, the
`u`-only L² difference energy `E_u` has a genuine time derivative
`∫₀¹ ∂τ[(lift w)²]` at `τ`.  Mirror of
`intervalDomainClassicalL2DifferenceEnergy_hasDerivAt_of_envelope`. -/
theorem intervalDomainL2UEnergy_hasDerivAt_of_envelope
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomain.Point → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) (min T₁ T₂))
    {bound : ℝ → ℝ}
    (hF_meas : ∀ᶠ s in 𝓝 τ,
        AEStronglyMeasurable
          (intervalDomainUEnergyIntegrand u₁ u₂ s)
          intervalDomainInteriorMeasure)
    (hF_int : IntervalIntegrable
        (intervalDomainUEnergyIntegrand u₁ u₂ τ) volume 0 1)
    (hF'_meas : AEStronglyMeasurable
        (intervalDomainUEnergyIntegrandDeriv u₁ u₂ τ)
        intervalDomainInteriorMeasure)
    (h_bound : ∀ᵐ y ∂intervalDomainInteriorMeasure,
        ∀ s ∈ Metric.ball τ δ,
          ‖intervalDomainUEnergyIntegrandDeriv u₁ u₂ s y‖ ≤ bound y)
    (hbound_int : Integrable bound intervalDomainInteriorMeasure) :
    HasDerivAt
      (intervalDomainClassicalL2DifferenceEnergyU u₁ u₂)
      (∫ y in (0 : ℝ)..1,
        intervalDomainUEnergyIntegrandDeriv u₁ u₂ τ y) τ := by
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball τ δ,
        HasDerivAt (fun r => intervalDomainUEnergyIntegrand u₁ u₂ r y)
          (intervalDomainUEnergyIntegrandDeriv u₁ u₂ s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    refine Filter.Eventually.of_forall (fun y hy s hs => ?_)
    exact intervalDomainUEnergyIntegrand_hasDerivAt_interior hsol₁ hsol₂ hy
      (hball hs)
  have hderiv :
      HasDerivAt
        (fun s => ∫ y in (0 : ℝ)..1,
          intervalDomainUEnergyIntegrand u₁ u₂ s y)
        (∫ y in (0 : ℝ)..1,
          intervalDomainUEnergyIntegrandDeriv u₁ u₂ τ y) τ :=
    intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff
  have hEeq : (intervalDomainClassicalL2DifferenceEnergyU u₁ u₂)
      = fun s => ∫ y in (0 : ℝ)..1,
          intervalDomainUEnergyIntegrand u₁ u₂ s y := by
    funext s
    rw [intervalDomainL2UEnergy_eq_integral]
    rfl
  rw [hEeq]
  exact hderiv
/-- **(D2) envelope from closed-slab joint continuity, and the `u`-energy
derivative.**  If the `u`-energy integrand's time-derivative field is jointly
continuous on the closed slab `Icc(τ−δ,τ+δ) ×ˢ Icc 0 1`, then
`exists_bound_of_continuousOn_slab` supplies the (D2) envelope and `E_u` has a
genuine time derivative at `τ`.  Mirror of
`intervalDomainClassicalL2DifferenceEnergy_hasDerivAt_of_slabContinuous`. -/
theorem intervalDomainL2UEnergy_hasDerivAt_of_slabContinuous
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomain.Point → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) (min T₁ T₂))
    (hF_meas : ∀ᶠ s in 𝓝 τ,
        AEStronglyMeasurable
          (intervalDomainUEnergyIntegrand u₁ u₂ s)
          intervalDomainInteriorMeasure)
    (hF_int : IntervalIntegrable
        (intervalDomainUEnergyIntegrand u₁ u₂ τ) volume 0 1)
    (hF'_meas : AEStronglyMeasurable
        (intervalDomainUEnergyIntegrandDeriv u₁ u₂ τ)
        intervalDomainInteriorMeasure)
    (hslab : ContinuousOn
        (Function.uncurry (intervalDomainUEnergyIntegrandDeriv u₁ u₂))
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0 : ℝ) 1)) :
    HasDerivAt
      (intervalDomainClassicalL2DifferenceEnergyU u₁ u₂)
      (∫ y in (0 : ℝ)..1,
        intervalDomainUEnergyIntegrandDeriv u₁ u₂ τ y) τ := by
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  exact intervalDomainL2UEnergy_hasDerivAt_of_envelope
    hsol₁ hsol₂ hδ hball hF_meas hF_int hF'_meas h_bound hbound_int
/-- The even reflection of a function continuous on `Icc 0 1` is `MemLp 2` on the
finite-measure interval `Ioc (-1) 1`.  (Continuity on the compact `[0,1]` gives a
uniform bound; the zero-extension reflection is `AEStronglyMeasurable` on the
restricted measure, and the measure is finite — so `MemLp.of_bound` applies.) -/
theorem evenReflection_memLp_two_of_continuousOn
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MemLp (unitIntervalEvenReflection (fun x => (g x : ℂ))) 2
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  classical
  set F : ℝ → ℂ := unitIntervalEvenReflection (fun x => (g x : ℂ)) with hF
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ Set.Icc (0:ℝ) 1, |g y| ≤ M := by
    obtain ⟨M, hMmem⟩ := (hcompact.image_of_continuousOn (hg.abs)).bddAbove
    exact ⟨M, fun y hy => hMmem ⟨y, hy, rfl⟩⟩
  have hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioc (-1:ℝ) 1)) := by
    have hcontOn : ContinuousOn F (Set.Ioc (-1:ℝ) 1) := by
      have habs : ContinuousOn (fun x : ℝ => |x|) (Set.Ioc (-1:ℝ) 1) :=
        continuous_abs.continuousOn
      have hmaps : Set.MapsTo (fun x : ℝ => |x|) (Set.Ioc (-1:ℝ) 1) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        refine ⟨abs_nonneg x, ?_⟩
        rw [abs_le]; constructor <;> [linarith [hx.1]; linarith [hx.2]]
      have hgc : ContinuousOn (fun x => (g x : ℂ)) (Set.Icc (0:ℝ) 1) :=
        (Complex.continuous_ofReal.comp_continuousOn hg)
      exact (hgc.comp habs hmaps)
    exact hcontOn.aestronglyMeasurable measurableSet_Ioc
  refine MemLp.of_bound hmeas M ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
  intro x hx
  have hxabs : |x| ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨abs_nonneg x, ?_⟩
    rw [abs_le]; constructor <;> [linarith [hx.1]; linarith [hx.2]]
  have hval : F x = ((g |x| : ℝ) : ℂ) := by rw [hF, unitIntervalEvenReflection]
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  exact hM _ hxabs
/-- The source `g(x) = ν·(lift(u t) x)^γ` is continuous on `Icc 0 1` for a
classical solution at an interior time `t` (conjunct 7 ⇒ lift `C²` on `Icc`). -/
theorem source_continuousOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x : ℝ => p.ν * intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0:ℝ) 1) := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hC2u := (hreg.2.2.2.2.1 t ht).1.1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) :=
    hC2u.continuousOn
  have hUpow : ContinuousOn (fun x : ℝ => intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0:ℝ) 1) :=
    hUcont.rpow_const (fun x _ => Or.inr p.hγ.le)
  exact continuousOn_const.mul hUpow
/-- **Source-coefficient `ℓ²` summability for classical solutions
(UNCONDITIONAL).**  The difference of the elliptic-source cosine coefficients of
two classical solutions at interior times has `ℓ²`-summable real-part squares —
exactly the `hsrc` side-hypothesis of `intervalNeumannResolverR_sup_lipschitz`
and `intervalNeumannResolverR_grad_sup_lipschitz`.  Proved from the L² mass of
the bounded source `ν u^γ` via `unitIntervalNeumannCosineCoeff_l2_bound`. -/
theorem source_resolverCoeff_re_sq_summable
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {t : ℝ} (ht₁ : t ∈ Set.Ioo (0 : ℝ) T₁) (ht₂ : t ∈ Set.Ioo (0 : ℝ) T₂) :
    Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u₁ t) k -
        intervalNeumannResolverSourceCoeff p (u₂ t) k).re) ^ 2 := by
  classical
  have hsingle : ∀ {Tj : ℝ} {uj vj : ℝ → intervalDomainPoint → ℝ},
      IsPaper2ClassicalSolution intervalDomain p Tj uj vj →
      t ∈ Set.Ioo (0:ℝ) Tj →
      Summable fun k : ℕ =>
        (intervalNeumannResolverSourceCoeff p (uj t) k).re ^ 2 := by
    intro Tj uj vj hsolj htj
    set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift (uj t) x ^ p.γ with hg
    have hgcont : ContinuousOn g (Set.Icc (0:ℝ) 1) := source_continuousOn_Icc hsolj htj
    set f : ℝ → ℂ := fun x => ((g x : ℝ) : ℂ) with hf
    have hfcontOn : ContinuousOn f (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact Complex.continuous_ofReal.comp_continuousOn hgcont
    have hfint : IntervalIntegrable f volume 0 1 := hfcontOn.intervalIntegrable
    have hfsq : IntervalIntegrable (fun x : ℝ => ‖f x‖ ^ 2) volume 0 1 :=
      ((hfcontOn.norm).pow 2).intervalIntegrable
    have hL2 : MemLp (unitIntervalEvenReflection f) 2
        (volume.restrict (Set.Ioc (-1:ℝ) 1)) :=
      evenReflection_memLp_two_of_continuousOn hgcont
    have hsum := (unitIntervalNeumannCosineCoeff_l2_bound hfint hL2 hfsq).1
    refine hsum.congr ?_
    intro k
    have : (intervalNeumannResolverSourceCoeff p (uj t) k).re =
        unitIntervalNeumannCosineCoeff f k := by
      simp only [intervalNeumannResolverSourceCoeff, hf, hg, Complex.ofReal_re]
    rw [this]
  have h1 := hsingle hsol₁ ht₁
  have h2 := hsingle hsol₂ ht₂
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
    ((h1.mul_left 2).add (h2.mul_left 2))
  intro k
  have hre : (intervalNeumannResolverSourceCoeff p (u₁ t) k -
      intervalNeumannResolverSourceCoeff p (u₂ t) k).re =
      (intervalNeumannResolverSourceCoeff p (u₁ t) k).re -
        (intervalNeumannResolverSourceCoeff p (u₂ t) k).re := by
    rw [Complex.sub_re]
  rw [hre]
  nlinarith [sq_nonneg ((intervalNeumannResolverSourceCoeff p (u₁ t) k).re -
    (intervalNeumannResolverSourceCoeff p (u₂ t) k).re),
    sq_nonneg ((intervalNeumannResolverSourceCoeff p (u₁ t) k).re +
    (intervalNeumannResolverSourceCoeff p (u₂ t) k).re)]
open Chemotaxis.IntervalResolverGradientTransfer in
/-- **The source-coefficient quadratic-decay datum (now PROVED for positive
classical solutions).**  For the solution's `u(·,t)`, the elliptic source
`ν·u(·,t)^γ` has cosine coefficients with quadratic decay `|ĝₖ| ≤ C/(kπ)²`.  By
sub-step (b1) this holds whenever `ν·u^γ` is `C²`-Neumann; since
`IsPaper2ClassicalSolution` now carries closed-domain positivity (the paper studies
*positive* classical solutions), `u(·,t)` is bounded away from `0` on `[0,1]`, so
`x ↦ x^γ` is `C^∞` on the range and `ν·u^γ` is genuinely `C²`-Neumann.  Hence this
datum is no longer a hypothesis: it is produced unconditionally by
`sourceCoeffQuadraticDecay_of_solution`. -/
structure SourceCoeffQuadraticDecay (p : CM2Params) (u : intervalDomainPoint → ℝ)
    where
  C : ℝ
  C_nonneg : 0 ≤ C
  decay : ∀ k : ℕ, 1 ≤ k →
    |(intervalNeumannResolverSourceCoeff p u k).re| ≤ C / ((k : ℝ) * Real.pi) ^ 2
/-- The lift of `u(·,t)` is strictly positive on the closed `[0,1]`, for a positive
classical solution. -/
theorem solution_lift_pos
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  rw [intervalDomainLift]
  simp only [hx, dif_pos]
  exact hsol.u_pos_prime ht.1 ht.2
/-- The elliptic source `g = ν·(lift(u t))^γ` is `C²` on the closed `[0,1]` for a
positive classical solution: `lift(u t)` is `C²` (conjunct 7) and bounded away from
`0` (positivity), so `x ↦ x^γ` composes to a `C²` function. -/
theorem source_contDiffOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 2 (fun x : ℝ => p.ν * intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0:ℝ) 1) := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hC2u := (hreg.2.2.2.2.1 t ht).1.1
  have hne : ∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u t) x ≠ 0 :=
    fun x hx => ne_of_gt (solution_lift_pos hsol ht x hx)
  have hpow : ContDiffOn ℝ 2 (fun x : ℝ => intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0:ℝ) 1) := hC2u.rpow_const_of_ne hne
  exact hpow.const_smul p.ν |>.congr (fun x _ => by rw [smul_eq_mul])
/-- The source's derivative vanishes (Mathlib-junk value) at the endpoints `0,1`:
the lift jumps at the endpoints (`lift(u t)` is `>0` there but `= 0` just outside
`[0,1]`, and `0^γ = 0` since `γ > 0`), so `g = ν·(lift(u t))^γ` is discontinuous,
hence not differentiable, hence `deriv g = 0` at the endpoint by convention.  This
matches the genuine homogeneous-Neumann content `g'(0⁺)=g'(1⁻)=0` recorded by the
one-sided endpoint limits. -/
theorem source_deriv_endpoint_eq_zero
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {e : ℝ} (he : e = 0 ∨ e = 1) :
    deriv (fun x : ℝ => p.ν * intervalDomainLift (u t) x ^ p.γ) e = 0 := by
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ with hg
  have heIcc : e ∈ Set.Icc (0:ℝ) 1 := by
    rcases he with rfl | rfl <;> constructor <;> norm_num
  -- `g e > 0` (positivity + `e ∈ [0,1]`).
  have hge_pos : 0 < g e := by
    rw [hg]
    exact mul_pos p.hν (Real.rpow_pos_of_pos (solution_lift_pos hsol ht e heIcc) _)
  -- `g` vanishes just outside `[0,1]` (lift is the zero-extension; `0^γ = 0`).
  have hg_out : ∀ x : ℝ, x ∉ Set.Icc (0:ℝ) 1 → g x = 0 := by
    intro x hx
    have hlift : intervalDomainLift (u t) x = 0 := by
      simp only [intervalDomainLift, dif_neg hx]
    rw [hg]; simp only [hlift, Real.zero_rpow p.hγ.ne', mul_zero]
  -- `g` is discontinuous at the endpoint: side-limit (outside `[0,1]`) is `0 ≠ g e`.
  refine deriv_zero_of_not_differentiableAt (fun hdiff => ?_)
  have hcont : ContinuousAt g e := hdiff.continuousAt
  rcases he with rfl | rfl
  · -- endpoint `0`: approach from the left, where `x < 0 ∉ [0,1]`, so `g = 0`.
    have htends : Filter.Tendsto g (nhdsWithin (0:ℝ) (Set.Iio 0)) (nhds (g 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hzeroT : Filter.Tendsto g (nhdsWithin (0:ℝ) (Set.Iio 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hg_out x (fun hxIcc => absurd hxIcc.1 (not_le.mpr hx))).symm
    have := tendsto_nhds_unique htends hzeroT
    rw [this] at hge_pos; exact lt_irrefl _ hge_pos
  · -- endpoint `1`: approach from the right, where `x > 1 ∉ [0,1]`, so `g = 0`.
    have htends : Filter.Tendsto g (nhdsWithin (1:ℝ) (Set.Ioi 1)) (nhds (g 1)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hzeroT : Filter.Tendsto g (nhdsWithin (1:ℝ) (Set.Ioi 1)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hg_out x (fun hxIcc => absurd hxIcc.2 (not_le.mpr hx))).symm
    have := tendsto_nhds_unique htends hzeroT
    rw [this] at hge_pos; exact lt_irrefl _ hge_pos
/-- On the open interior `(0,1)`, the source derivative is the chain-rule value
`deriv g x = ν · (γ · u^{γ-1}) · u'`, where `u = lift(u t)`. -/
theorem source_deriv_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun y : ℝ => p.ν * intervalDomainLift (u t) y ^ p.γ) x =
      p.ν * (p.γ * intervalDomainLift (u t) x ^ (p.γ - 1) *
        deriv (intervalDomainLift (u t)) x) := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hC2u := (hreg.2.2.2.2.1 t ht).1.1
  have hxIcc : x ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hx
  -- `lift(u t)` is differentiable at the interior point `x`.
  have hmem : Set.Icc (0:ℝ) 1 ∈ nhds x := by
    rw [mem_nhds_iff]
    exact ⟨Set.Ioo (0:ℝ) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hx⟩
  have hUdiff : DifferentiableAt ℝ (intervalDomainLift (u t)) x :=
    (hC2u.differentiableOn (by norm_num)).differentiableAt hmem
  have hUhas : HasDerivAt (intervalDomainLift (u t))
      (deriv (intervalDomainLift (u t)) x) x := hUdiff.hasDerivAt
  have hne : intervalDomainLift (u t) x ≠ 0 :=
    ne_of_gt (solution_lift_pos hsol ht x hxIcc)
  have hpow : HasDerivAt (fun y : ℝ => intervalDomainLift (u t) y ^ p.γ)
      (p.γ * intervalDomainLift (u t) x ^ (p.γ - 1) *
        deriv (intervalDomainLift (u t)) x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hne)).comp x hUhas
  have hg : HasDerivAt (fun y : ℝ => p.ν * intervalDomainLift (u t) y ^ p.γ)
      (p.ν * (p.γ * intervalDomainLift (u t) x ^ (p.γ - 1) *
        deriv (intervalDomainLift (u t)) x)) x := hpow.const_mul p.ν
  exact hg.deriv
/-- The source derivative tends to `0` at each endpoint along the one-sided
interior approach (genuine homogeneous Neumann for `g`): on `(0,1)` it equals the
chain-rule value `ν·γ·u^{γ-1}·u'`, and `u' → 0` (conjunct 6) while `u^{γ-1}` is
continuous and positive. -/
theorem source_deriv_tendsto_endpoint
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    Filter.Tendsto (deriv (fun y : ℝ => p.ν * intervalDomainLift (u t) y ^ p.γ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (deriv (fun y : ℝ => p.ν * intervalDomainLift (u t) y ^ p.γ))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hC2u := (hreg.2.2.2.2.1 t ht).1.1
  have h6u := (hreg.2.2.2.1 t ht).1
  obtain ⟨htend0u, htend1u⟩ := h6u
  -- continuity of `y ↦ u^{γ-1}` on `[0,1]` (lift `C²` ⇒ continuous; positive ⇒ rpow ok).
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) :=
    hC2u.continuousOn
  have hpowcont : ContinuousOn (fun y : ℝ => intervalDomainLift (u t) y ^ (p.γ - 1))
      (Set.Icc (0:ℝ) 1) :=
    hUcont.rpow_const (fun y hy => Or.inl (ne_of_gt (solution_lift_pos hsol ht y hy)))
  -- filter rewrites: near `0`, `𝓝[>]0 = 𝓝[Ioo 0 1]0`; near `1`, `𝓝[<]1 = 𝓝[Ioo 0 1]1`.
  have hfilt0 : nhdsWithin (0:ℝ) (Set.Ioi 0) = nhdsWithin (0:ℝ) (Set.Ioo 0 1) := by
    have : Set.Ioo (0:ℝ) 1 = Set.Ioi (0:ℝ) ∩ Set.Iio 1 := by
      ext y; simp [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]
    rw [this, nhdsWithin_inter_of_mem']
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hfilt1 : nhdsWithin (1:ℝ) (Set.Iio 1) = nhdsWithin (1:ℝ) (Set.Ioo 0 1) := by
    have : Set.Ioo (0:ℝ) 1 = Set.Iio (1:ℝ) ∩ Set.Ioi 0 := by
      ext y; simp [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]; tauto
    rw [this, nhdsWithin_inter_of_mem']
    exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  constructor
  · -- endpoint `0`.
    rw [hfilt0]
    -- on `Ioo 0 1`, `deriv g = ν·γ·u^{γ-1}·u'`.
    have hEq : deriv (fun y : ℝ => p.ν * intervalDomainLift (u t) y ^ p.γ)
        =ᶠ[nhdsWithin (0:ℝ) (Set.Ioo 0 1)]
        (fun y : ℝ => p.ν * (p.γ * intervalDomainLift (u t) y ^ (p.γ - 1) *
          deriv (intervalDomainLift (u t)) y)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact source_deriv_interior hsol ht hy
    refine Filter.Tendsto.congr' hEq.symm ?_
    -- `u^{γ-1} → (lift 0)^{γ-1}`, `u' → 0`, product → 0.
    have hp1 : Filter.Tendsto (fun y : ℝ => intervalDomainLift (u t) y ^ (p.γ - 1))
        (nhdsWithin (0:ℝ) (Set.Ioo 0 1))
        (nhds (intervalDomainLift (u t) 0 ^ (p.γ - 1))) :=
      ((hpowcont 0 (by constructor <;> norm_num)).mono
        Set.Ioo_subset_Icc_self).tendsto
    have hp2 : Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0:ℝ) (Set.Ioo 0 1)) (nhds 0) :=
      htend0u.mono_left (nhdsWithin_mono _ (fun y hy => hy.1))
    have hcomb := ((hp1.const_mul p.γ).mul hp2).const_mul p.ν
    simpa using hcomb
  · -- endpoint `1`.
    rw [hfilt1]
    have hEq : deriv (fun y : ℝ => p.ν * intervalDomainLift (u t) y ^ p.γ)
        =ᶠ[nhdsWithin (1:ℝ) (Set.Ioo 0 1)]
        (fun y : ℝ => p.ν * (p.γ * intervalDomainLift (u t) y ^ (p.γ - 1) *
          deriv (intervalDomainLift (u t)) y)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact source_deriv_interior hsol ht hy
    refine Filter.Tendsto.congr' hEq.symm ?_
    have hp1 : Filter.Tendsto (fun y : ℝ => intervalDomainLift (u t) y ^ (p.γ - 1))
        (nhdsWithin (1:ℝ) (Set.Ioo 0 1))
        (nhds (intervalDomainLift (u t) 1 ^ (p.γ - 1))) :=
      ((hpowcont 1 (by constructor <;> norm_num)).mono
        Set.Ioo_subset_Icc_self).tendsto
    have hp2 : Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1:ℝ) (Set.Ioo 0 1)) (nhds 0) :=
      htend1u.mono_left (nhdsWithin_mono _ (fun y hy => hy.2))
    have hcomb := ((hp1.const_mul p.γ).mul hp2).const_mul p.ν
    simpa using hcomb
/-- **`SourceCoeffQuadraticDecay` is UNCONDITIONAL for a positive classical
solution.**  The elliptic source `g = ν·u(·,t)^γ` is `C²`-Neumann on `[0,1]`
(positivity ⇒ `u` bounded away from `0` ⇒ `x^γ` is `C^∞` on the range, chain rule),
so the proven `IntervalCosineCoeffDecay.cosineCoeff_decay` gives the quadratic decay
`|ĝₖ| ≤ M/(kπ)²`.  Reading off `(intervalNeumannResolverSourceCoeff p (u t) k).re =
2·∫₀¹ cos(kπx)·g` (for `k ≥ 1`) yields the `decay` field with `C = 2M`. -/
noncomputable def sourceCoeffQuadraticDecay_of_solution
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    SourceCoeffQuadraticDecay p (u t) := by
  classical
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ with hg
  have hC2g : ContDiffOn ℝ 2 g (Set.Icc (0:ℝ) 1) := source_contDiffOn_Icc hsol ht
  have hbc0 : deriv g 0 = 0 := source_deriv_endpoint_eq_zero hsol ht (Or.inl rfl)
  have hbc1 : deriv g 1 = 0 := source_deriv_endpoint_eq_zero hsol ht (Or.inr rfl)
  obtain ⟨htend0, htend1⟩ := source_deriv_tendsto_endpoint hsol ht
  -- uniform `|ĝ''ₙ| ≤ M` bound (choose `M` from the existence statement).
  let Mspec := Chemotaxis.IntervalCosineCoeffDecay.exists_laplacianCoeff_bound hC2g
  refine ⟨2 * Mspec.choose, ?_, ?_⟩
  · have := Mspec.choose_spec.1; positivity
  · intro k hk
    have hMnonneg := Mspec.choose_spec.1
    have hMbound := Mspec.choose_spec.2
    have hdec := Chemotaxis.IntervalCosineCoeffDecay.cosineCoeff_decay hC2g htend0 htend1
      hbc0 hbc1 hMnonneg hMbound hk
    have hkne : k ≠ 0 := by omega
    have hre_eq : (intervalNeumannResolverSourceCoeff p (u t) k).re =
        2 * ∫ x in (0:ℝ)..1, Real.cos ((k:ℝ) * Real.pi * x) * g x := by
      simp only [intervalNeumannResolverSourceCoeff, Complex.ofReal_re,
        unitIntervalNeumannCosineCoeff, if_neg hkne, hg]
      rw [unitIntervalCosineRawCoeff]
      have hcast : (fun x : ℝ => (Real.cos ((k:ℝ) * Real.pi * x) : ℂ) *
            ((p.ν * intervalDomainLift (u t) x ^ p.γ : ℝ) : ℂ))
          = (fun x : ℝ => ((Real.cos ((k:ℝ) * Real.pi * x) *
              (p.ν * intervalDomainLift (u t) x ^ p.γ) : ℝ) : ℂ)) := by
        funext x; push_cast; ring
      rw [hcast, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [hre_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc 2 * |∫ x in (0:ℝ)..1, Real.cos ((k:ℝ) * Real.pi * x) * g x|
        ≤ 2 * (Mspec.choose / ((k:ℝ) * Real.pi) ^ 2) :=
          mul_le_mul_of_nonneg_left hdec (by norm_num)
      _ = 2 * Mspec.choose / ((k:ℝ) * Real.pi) ^ 2 := by ring
open Chemotaxis.IntervalResolverGradientTransfer in
/-- **Static gradient control from the source-decay input (b1 ⇒ b2, assembled).**

Given the source quadratic-decay input for the solution's `u(·,t)`, the spatial
derivative of the resolver value series (which equals `v(·,t)` on the interior by
`solution_v_resolverCoeff_eq`) is the termwise-differentiated gradient series
`intervalNeumannResolverRGrad p (u t)`, at every point of `[0,1]`.  This is exactly
the `∂ₓ(v−V)` static-control identity the chemotaxis energy term consumes —
holds MODULO `SourceCoeffQuadraticDecay`. -/
theorem solution_resolver_grad_hasDerivAt_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun z : ℝ => ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
        Real.cos ((k : ℝ) * Real.pi * z))
      (intervalNeumannResolverRGrad p u ⟨y, hy⟩) y := by
  have hmaj :=
    resolverGrad_majorant_summable_of_sourceDecay hdecay.C_nonneg hdecay.decay
  exact resolverR_hasDerivAt_grad hmaj y hy
open Chemotaxis.IntervalResolverGradientTransfer in
/-- **The static `∂ₓ(v−V)` control is now UNCONDITIONAL for positive classical
solutions.**  Feeding the proven `sourceCoeffQuadraticDecay_of_solution` (the last
former analytic blocker, discharged from closed-domain positivity + conjunct-7
`C²`-Neumann) into `solution_resolver_grad_hasDerivAt_of_sourceDecay`, the spatial
derivative of the resolver value series equals the termwise gradient series at every
point of `[0,1]` — with NO remaining hypothesis.  This is exactly the static
chemotaxis-gradient identity the `E_u' ≤ K·E_u` energy inequality consumes. -/
theorem solution_resolver_grad_hasDerivAt
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun z : ℝ => ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        Real.cos ((k : ℝ) * Real.pi * z))
      (intervalNeumannResolverRGrad p (u t) ⟨y, hy⟩) y :=
  solution_resolver_grad_hasDerivAt_of_sourceDecay
    (sourceCoeffQuadraticDecay_of_solution hsol ht) hy
end
end Chemotaxis.Paper2
end


