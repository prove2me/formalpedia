-- Prove2me | Definitions.hex_51.hex_01.Def_Chemotaxis_PDE_Interval_IntervalDomainExistence
-- name    : Chemotaxis_PDE_Interval_IntervalDomainExistence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:24.204124+00:00
-- url     : https://prove2.me/theorems/5101e151-cd49-5ec7-ad51-68ddb1736a30
-- title:
--   Classical existence and continuation on the interval
-- statement:
--   Let $I=[0,1]$. A spatially constant profile with value $c\in\mathbb R$ is the function $x\mapsto c$ on $I$. For a spatially constant density with value $\phi$, the elliptic relation gives the chemical concentration $(\nu/\mu)\phi^\gamma$. The logistic reaction operator on interval profiles is defined by
--   $$
--   F(u)(x)=u(x)\bigl(a-bu(x)^\alpha\bigr),\qquad x\in I.
--   $$
--   An auxiliary Lipschitz estimate states that for every $M>0$ there exists $L>0$, depending on $a,b,\alpha,M$, such that $|F(s_1)-F(s_2)|\le L|s_1-s_2|$ for all real $s_1,s_2$ with $|s_1|\le M$ and $|s_2|\le M$, where $F$ denotes the same scalar reaction. The lift of an interval function to $\mathbb R$ preserves the zero function and preserves any absolute bound $C\ge0$ valid at every point of $I$. If $M>0$ and $|u(y)|\le M$ for every $y\in I$, then $|F(u)(y)|\le M(a+bM^\alpha)$ for every $y\in I$, and the same bound holds for the lifted reaction at every real point.
--
--   For a prescribed datum $u_0$, a classical horizon is reachable if $T>0$ and there exists a classical solution pair $(u,v)$ on $(0,T)$ with initial trace $u_0$ for $u$. A finite solution on a reachable horizon consists of the positive horizon, the pair, its classical solution property, and its initial trace. The reachable horizons form a set $\mathcal H(u_0)$. Reachability for arbitrarily long times means that every $T>0$ belongs to this set. Reachability past $T$ means that some $T'>T$ belongs to it. The candidate maximal time in the bounded branch is
--   $$
--   T_{\mathrm{sup}}=\sup\mathcal H(u_0).
--   $$
--   This real supremum is used only in the bounded branch and does not represent a maximal time in the unbounded branch. The associated constructions select reachable horizons above a given time and their corresponding solution pairs. The bounded branch also introduces fields assembled from finite solutions, a notion of pointwise boundedness before a horizon, and a condition expressing control of that boundedness by the supremum norm. In the arbitrarily long branch, the two assembled fields at each $t>0$ are taken from the same finite solution on the horizon $t+1$. Both fields are set to zero for $t\le0$.
--
--   The regularity condition for a Duhamel fixed point requires a corresponding chemical field and includes strict positivity of the density at every $x\in I$ and $0<t<T$, together with nonnegativity of the chemical concentration. Overlap uniqueness requires any two finite classical solution pairs with the same initial datum to agree at every spatial point for $0<t<\min\{T_1,T_2\}$. One formulation quantifies over positive initial data before quantifying over the two horizons and pairs. The datum-specific formulation fixes $u_0$ before imposing agreement for all such horizons and pairs. The locality condition states that a pair agreeing pointwise with a classical solution throughout $(0,T)\times I$ is itself classical on that open time interval. Global existence for a datum means that a single classical pair exists for all positive times with the prescribed initial trace. The existence package records local existence for positive initial data and approach to the initial datum in the supremum norm, while formulating its global component existentially without imposing any classical solution condition on an arbitrary finite-horizon pair beyond its horizon. The global assembly condition states that for every positive initial datum, reachability at every positive horizon implies global existence for that datum.
--
--   These objects distinguish existence on individual finite horizons from existence of a single global solution. The reaction estimates control the source on bounded profiles, the fixed-point regularity condition specifies the passage to a classical solution, and overlap uniqueness and locality specify the compatibility required when assembling solutions across horizons.
-- source:
--   Chemotaxis/PDE/Interval/IntervalDomainExistence.lean, lines 42-2932, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.IntervalDomainExistence
/-- The elliptic relation v = (ν/μ)u^γ for constant-in-space functions. -/
def ellipticV (p : CM2Params) (φ : ℝ) : ℝ := (p.ν / p.μ) * φ ^ p.γ
/-- A spatially constant function on intervalDomainPoint. -/
def constOnInterval (c : ℝ) : intervalDomainPoint → ℝ := fun _ => c
/-- The logistic reaction source F(u)(x) = u(x)(a - b·u(x)^α) on
intervalDomainPoint. -/
def intervalLogisticSource (p : CM2Params) (u : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) : ℝ :=
  u x * (p.a - p.b * (u x) ^ p.α)
/-- The logistic source F(u) = u(a - bu^α) is Lipschitz on bounded sets.
For |u₁|, |u₂| ≤ M: |F(u₁) - F(u₂)| ≤ L · |u₁ - u₂| where
L depends on a, b, α, M. -/
theorem intervalLogisticSource_lipschitz (p : CM2Params) {M : ℝ} (hM : 0 < M) :
    ∃ L > 0, ∀ u₁ u₂ : ℝ, |u₁| ≤ M → |u₂| ≤ M →
    |u₁ * (p.a - p.b * u₁ ^ p.α) - u₂ * (p.a - p.b * u₂ ^ p.α)| ≤
      L * |u₁ - u₂| := by
  -- F(u) = a·u - b·u^{α+1}, F'(u) = a - b(α+1)u^α
  -- |F'(u)| ≤ a + b(α+1)M^α + 1 =: L on [-M, M]
  have hα_pos : 0 < p.α := p.hα
  have hα0 : 0 ≤ p.α := hα_pos.le
  have hα1 : 1 ≤ p.α + 1 := by linarith
  have hM0 : 0 ≤ M := le_of_lt hM
  have hMpow_pos : 0 < M ^ p.α := Real.rpow_pos_of_pos hM p.α
  set C := p.a + p.b * (p.α + 1) * M ^ p.α + 1 with hC_def
  have hC_pos : 0 < C := by
    have : 0 ≤ p.b * (p.α + 1) * M ^ p.α :=
      mul_nonneg (mul_nonneg p.hb (by linarith : 0 ≤ p.α + 1)) hMpow_pos.le
    linarith [p.ha]
  refine ⟨C, hC_pos, ?_⟩
  intro u₁ u₂ hu₁ hu₂
  -- Define f and its pointwise derivative
  let f : ℝ → ℝ := fun x => p.a * x - p.b * x ^ (p.α + 1)
  let fp : ℝ → ℝ := fun x => p.a - p.b * ((p.α + 1) * x ^ p.α)
  have hu₁s : u₁ ∈ Set.Icc (-M) M := abs_le.mp hu₁
  have hu₂s : u₂ ∈ Set.Icc (-M) M := abs_le.mp hu₂
  -- f agrees with u * (a - b * u^α) for all u
  have hf_eq : ∀ u : ℝ, f u = u * (p.a - p.b * u ^ p.α) := by
    intro u
    simp only [f]
    by_cases hu : u = 0
    · subst hu; simp [Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < p.α + 1))]
    · have : u ^ (p.α + 1) = u * u ^ p.α := by
        rw [Real.rpow_add_one hu]; ring
      rw [this]; ring
  -- HasDerivWithinAt for f
  have hder : ∀ x ∈ Set.Icc (-M) M,
      HasDerivWithinAt f (fp x) (Set.Icc (-M) M) x := by
    intro x _hx
    have hp : HasDerivAt (fun y : ℝ => y ^ (p.α + 1)) ((p.α + 1) * x ^ p.α) x := by
      have h := Real.hasDerivAt_rpow_const (x := x) (p := p.α + 1) (Or.inr hα1)
      simp only [show p.α + 1 - 1 = p.α from by ring] at h
      exact h
    have hF : HasDerivAt f (fp x) x := by
      have h1 := hasDerivAt_id x |>.const_mul p.a
      have h2 := hp.const_mul p.b
      have := h1.sub h2
      have hfe : f = (fun y => p.a * id y) - fun y => p.b * y ^ (p.α + 1) := by
        funext y
        simp [f]
      have hfd : fp x = p.a * 1 - p.b * ((p.α + 1) * x ^ p.α) := by
        simp [fp]
      rw [hfe, hfd]
      exact this
    exact hF.hasDerivWithinAt
  -- Bound |fp(x)| ≤ C on [-M, M]
  have hbound : ∀ x ∈ Set.Icc (-M) M, ‖fp x‖ ≤ C := by
    intro x hx
    have hxabs : |x| ≤ M := abs_le.mpr hx
    have hxpow : |x ^ p.α| ≤ M ^ p.α := by
      calc |x ^ p.α| ≤ |x| ^ p.α := Real.abs_rpow_le_abs_rpow x p.α
        _ ≤ M ^ p.α := Real.rpow_le_rpow (abs_nonneg x) hxabs hα0
    have hcoeff_nn : 0 ≤ p.b * ((p.α + 1) * |x ^ p.α|) :=
      mul_nonneg p.hb (mul_nonneg (by linarith : 0 ≤ p.α + 1) (abs_nonneg _))
    simp only [fp, C, Real.norm_eq_abs]
    calc |p.a - p.b * ((p.α + 1) * x ^ p.α)|
        ≤ |p.a| + |p.b * ((p.α + 1) * x ^ p.α)| := by
          calc |p.a - p.b * ((p.α + 1) * x ^ p.α)|
              = |p.a + (-(p.b * ((p.α + 1) * x ^ p.α)))| := by ring_nf
            _ ≤ |p.a| + |-(p.b * ((p.α + 1) * x ^ p.α))| := abs_add_le _ _
            _ = |p.a| + |p.b * ((p.α + 1) * x ^ p.α)| := by rw [abs_neg]
      _ = p.a + p.b * ((p.α + 1) * |x ^ p.α|) := by
          rw [abs_of_nonneg p.ha, abs_mul, abs_mul,
              abs_of_nonneg p.hb, abs_of_nonneg (by linarith : 0 ≤ p.α + 1)]
      _ ≤ p.a + p.b * ((p.α + 1) * M ^ p.α) := by
          have : p.b * ((p.α + 1) * |x ^ p.α|) ≤ p.b * ((p.α + 1) * M ^ p.α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hxpow (by linarith : 0 ≤ p.α + 1)) p.hb
          linarith
      _ ≤ C := by simp [hC_def]; ring_nf; linarith
  -- Apply mean value theorem
  have hmv : ‖f u₁ - f u₂‖ ≤ C * ‖u₁ - u₂‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hbound (convex_Icc (-M) M) hu₂s hu₁s
  rw [hf_eq u₁, hf_eq u₂] at hmv
  simpa [Real.norm_eq_abs] using hmv
/-- The lift of a function on intervalDomainPoint preserves absolute
value bounds: if `|f(y)| ≤ C` for all `y : intervalDomainPoint`, then
`|intervalDomainLift f x| ≤ C` for all `x : ℝ`. -/
theorem intervalDomainLift_abs_le
    {f : intervalDomainPoint → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y : intervalDomainPoint, |f y| ≤ C) :
    ∀ x : ℝ, |intervalDomainLift f x| ≤ C := by
  intro x
  unfold intervalDomainLift
  split_ifs with hx
  · exact hf ⟨x, hx⟩
  · simp only [abs_zero]; exact hC
/-- Pointwise bound on the logistic source: if `|u(y)| ≤ M`, then
`|F(u)(y)| ≤ M · (a + b · M^α)`.  Uses the triangle inequality
and monotonicity of `rpow`. -/
theorem intervalLogisticSource_abs_bound
    (p : CM2Params) {M : ℝ} (hM : 0 < M)
    {u : intervalDomainPoint → ℝ}
    (hu : ∀ y, |u y| ≤ M) (y : intervalDomainPoint) :
    |intervalLogisticSource p u y| ≤ M * (p.a + p.b * M ^ p.α) := by
  unfold intervalLogisticSource
  have hMnn : 0 ≤ M := le_of_lt hM
  rw [abs_mul]
  have hpow_bound : |u y ^ p.α| ≤ M ^ p.α := by
    calc |u y ^ p.α| ≤ |u y| ^ p.α := Real.abs_rpow_le_abs_rpow _ _
      _ ≤ M ^ p.α := Real.rpow_le_rpow (abs_nonneg _) (hu y) p.hα.le
  have hterm : |p.a - p.b * u y ^ p.α| ≤ p.a + p.b * M ^ p.α := by
    calc |p.a - p.b * u y ^ p.α|
        ≤ |p.a| + |p.b * u y ^ p.α| := abs_sub _ _
      _ = p.a + p.b * |u y ^ p.α| := by
          rw [abs_of_nonneg p.ha, abs_mul, abs_of_nonneg p.hb]
      _ ≤ p.a + p.b * M ^ p.α := by
          linarith [mul_le_mul_of_nonneg_left hpow_bound p.hb]
  calc |u y| * |p.a - p.b * u y ^ p.α|
      ≤ M * (p.a + p.b * M ^ p.α) :=
        mul_le_mul (hu y) hterm (abs_nonneg _) hMnn
/-- Lifted source bound: if `|u(y)| ≤ M` for all `y`, then the lift
of the source is also bounded by `M · (a + b · M^α)`. -/
theorem intervalLogisticSource_lift_abs_bound
    (p : CM2Params) {M : ℝ} (hM : 0 < M)
    {u : intervalDomainPoint → ℝ}
    (hu : ∀ y, |u y| ≤ M) :
    ∀ x : ℝ, |intervalDomainLift (intervalLogisticSource p u) x| ≤
      M * (p.a + p.b * M ^ p.α) := by
  have hS : 0 ≤ M * (p.a + p.b * M ^ p.α) := by
    apply mul_nonneg hM.le
    have : 0 ≤ p.b * M ^ p.α :=
      mul_nonneg p.hb (Real.rpow_nonneg hM.le _)
    linarith [p.ha]
  exact intervalDomainLift_abs_le hS
    (fun y => intervalLogisticSource_abs_bound p hM hu y)
@[simp] theorem intervalDomainLift_zero :
    intervalDomainLift (fun _ : intervalDomainPoint => 0) = fun _ : ℝ => 0 := by
  ext x
  simp [intervalDomainLift]
/-- Properties that upgrade a Duhamel fixed point u to a classical solution.
These are genuine PDE results, not formalization scaffolding. -/
def RegularityBootstrap (p : CM2Params) (T : ℝ)
    (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∃ v : ℝ → intervalDomainPoint → ℝ,
    (∀ t x, 0 < t → t < T → 0 < u t x) ∧
    -- Nonnegativity of the chemical concentration `v` (positive classical sol.)
    (∀ t x, 0 < t → t < T → 0 ≤ v t x) ∧
    (∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv u t x =
        intervalDomain.laplacian (u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (u t) (v t) x
          + u t x * (p.a - p.b * (u t x) ^ p.α)) ∧
    (∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
      0 = intervalDomain.laplacian (v t) x
        - p.μ * v t x + p.ν * (u t x) ^ p.γ) ∧
    (∀ t x, 0 < t → t < T → x ∈ intervalDomain.boundary →
      intervalDomain.normalDeriv (u t) x = 0 ∧
      intervalDomain.normalDeriv (v t) x = 0) ∧
    intervalDomainClassicalRegularity T u v ∧
    InitialTrace intervalDomain u₀ u
/-- A time horizon is reachable if there is a classical interval solution up to
that horizon with the prescribed initial trace. -/
def ReachableClassicalHorizon
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomain p T u v ∧
      InitialTrace intervalDomain u₀ u
/-- The set of all reachable classical horizons for the initial datum. -/
def reachableClassicalHorizonSet
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : Set ℝ :=
  {T | ReachableClassicalHorizon p u₀ T}
/-- The global branch of the standard maximal-continuation statement:
arbitrarily long finite horizons are reachable. -/
def ReachableArbitrarilyLong
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : Prop :=
  ∀ T > 0, ReachableClassicalHorizon p u₀ T
/-- Finite candidate for the maximal reachable horizon, used only in the
bounded-horizon branch.  In the global branch the reachable horizons are
unbounded, so no finite `sSup` represents the maximal time. -/
noncomputable def finiteMaximalReachableHorizon
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : ℝ :=
  sSup (reachableClassicalHorizonSet p u₀)
/-- A horizon can be continued past if a strictly larger classical horizon is
reachable with the same initial trace. -/
def ReachablePast
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (T : ℝ) : Prop :=
  ∃ T' > T, ReachableClassicalHorizon p u₀ T'
/-- A genuine global interval-domain classical solution with the prescribed
initial trace. -/
def IntervalDomainGlobalSolutionFor
    (p : CM2Params) (u₀ : intervalDomain.Point → ℝ) : Prop :=
  ∃ u v : ℝ → intervalDomain.Point → ℝ,
    IsPaper2GlobalClassicalSolution intervalDomain p u v ∧
    InitialTrace intervalDomain u₀ u
/-- Corrected Theorem 1.1 existence package: local existence and initial
sup-norm approach are as before, but the global component is existential.  It
does not require an arbitrary finite-horizon tail to be valid after its horizon. -/
structure IntervalDomainGlobalSolutionExists (p : CM2Params) where
  localExistence :
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → intervalDomain.Point → ℝ,
          IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
          InitialTrace intervalDomain u₀ u
  initialSupNormApproach :
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
      ∀ T > 0, ∀ u v : ℝ → intervalDomain.Point → ℝ,
        IsPaper2ClassicalSolution intervalDomain p T u v →
        InitialTrace intervalDomain u₀ u →
          ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧ ∀ t, 0 < t → t < δ →
            intervalDomain.supNorm (u t) ≤ intervalDomain.supNorm u₀ + ε
  globalSolutionExists :
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
        1 ≤ p.m → IntervalDomainGlobalSolutionFor p u₀
/-- A gluing/uniqueness theorem converting arbitrarily long finite reachable
horizons into one global classical solution.  This is the analytic content that
prevents choosing unrelated solutions independently at each horizon. -/
def GlobalSolutionGluingFromReachability (p : CM2Params) : Prop :=
  ∀ u₀ : intervalDomain.Point → ℝ,
    PositiveInitialDatum intervalDomain u₀ →
      ReachableArbitrarilyLong p u₀ →
        IntervalDomainGlobalSolutionFor p u₀
/-- A packaged finite reachable classical solution on one horizon. -/
structure ReachableClassicalSolutionData
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (T : ℝ) where
  T_pos : 0 < T
  u : ℝ → intervalDomainPoint → ℝ
  v : ℝ → intervalDomainPoint → ℝ
  sol : IsPaper2ClassicalSolution intervalDomain p T u v
  trace : InitialTrace intervalDomain u₀ u
/-- Repackage the existing reachability predicate as structured data. -/
noncomputable def reachableClassicalSolutionDataOfReach
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {T : ℝ}
    (hreach : ReachableClassicalHorizon p u₀ T) :
    ReachableClassicalSolutionData p u₀ T :=
  { T_pos := hreach.1
    u := Classical.choose hreach.2
    v := Classical.choose (Classical.choose_spec hreach.2)
    sol := (Classical.choose_spec (Classical.choose_spec hreach.2)).1
    trace := (Classical.choose_spec (Classical.choose_spec hreach.2)).2 }
/-- PDE uniqueness frontier needed for gluing: two finite interval solutions
with the same initial datum agree on the overlap of their horizons. -/
def IntervalClassicalSolutionOverlapUnique (p : CM2Params) : Prop :=
  ∀ {u₀ : intervalDomainPoint → ℝ},
    PositiveInitialDatum intervalDomain u₀ →
  ∀ {T₁ T₂ : ℝ}
    (d₁ : ReachableClassicalSolutionData p u₀ T₁)
    (d₂ : ReachableClassicalSolutionData p u₀ T₂),
      ∀ t, 0 < t → t < min T₁ T₂ →
        ∀ x : intervalDomainPoint, d₁.u t x = d₂.u t x ∧ d₁.v t x = d₂.v t x
/-- Datum-specific overlap uniqueness.  This is the faithful gluing interface
when the Cauchy theory is available only for a strengthened datum class (such
as the paper's uniformly positive data). -/
def IntervalClassicalSolutionOverlapUniqueAt
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : Prop :=
  ∀ {T₁ T₂ : ℝ}
    (d₁ : ReachableClassicalSolutionData p u₀ T₁)
    (d₂ : ReachableClassicalSolutionData p u₀ T₂),
      ∀ t, 0 < t → t < min T₁ T₂ →
        ∀ x : intervalDomainPoint, d₁.u t x = d₂.u t x ∧ d₁.v t x = d₂.v t x
/-- Locality frontier for the formal `IsPaper2ClassicalSolution` predicate:
if a candidate agrees pointwise with a known classical solution throughout
`(0,T)`, then it is itself a classical solution on `T`.

For the concrete interval domain this should follow from local equality and
`Filter.EventuallyEq` transport of time/spatial derivatives, plus transport of
the sup-norm regularity field.  It is kept explicit because it is a separate
calculus/locality layer from PDE uniqueness. -/
def ClassicalSolutionLocalityUnderIooAgreement (p : CM2Params) : Prop :=
  ∀ {T : ℝ} {u v U V : ℝ → intervalDomainPoint → ℝ},
    0 < T →
      IsPaper2ClassicalSolution intervalDomain p T U V →
      (∀ t, 0 < t → t < T →
        ∀ x : intervalDomainPoint, u t x = U t x ∧ v t x = V t x) →
        IsPaper2ClassicalSolution intervalDomain p T u v
/-- Canonical pointwise glued `u`: at each positive time `t`, choose the
finite reachable witness on horizon `t + 1`.  Nonpositive times are irrelevant
to the Paper 2 classical/global predicates and are filled with zero. -/
noncomputable def reachableArbitrarilyLongGluedU
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hreach : ReachableArbitrarilyLong p u₀) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if ht : 0 < t then
      (reachableClassicalSolutionDataOfReach
        (hreach (t + 1) (by linarith))).u t x
    else 0
/-- Canonical pointwise glued `v`, using the same horizon choice as
`reachableArbitrarilyLongGluedU`. -/
noncomputable def reachableArbitrarilyLongGluedV
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hreach : ReachableArbitrarilyLong p u₀) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if ht : 0 < t then
      (reachableClassicalSolutionDataOfReach
        (hreach (t + 1) (by linarith))).v t x
    else 0
/-- Pick a reachable horizon strictly above any `t < T*`.  Exists because
`t < sSup` and the reachable set is non-empty `BddAbove`. -/
 noncomputable def pickReachableAbove
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSet p u₀))
    (hne : (reachableClassicalHorizonSet p u₀).Nonempty)
    {t : ℝ} (ht : t < finiteMaximalReachableHorizon p u₀) :
    {T : ℝ // ReachableClassicalHorizon p u₀ T ∧ t < T} :=
  let h : ∃ T ∈ reachableClassicalHorizonSet p u₀, t < T :=
    (lt_csSup_iff hbdd hne).mp ht
  ⟨Classical.choose h,
    (Classical.choose_spec h).1,
    (Classical.choose_spec h).2⟩
/-- The packaged reachable witness chosen by `pickReachableAbove`. -/
 noncomputable def pickReachableAboveData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSet p u₀))
    (hne : (reachableClassicalHorizonSet p u₀).Nonempty)
    {t : ℝ} (ht : t < finiteMaximalReachableHorizon p u₀) :
    ReachableClassicalSolutionData p u₀
      (pickReachableAbove hbdd hne ht).1 :=
  reachableClassicalSolutionDataOfReach
    (pickReachableAbove hbdd hne ht).2.1
/-- Glued `u` for the bounded reachable-horizon case: at every interior time
`t ∈ (0, T*)` use the witness on the chosen horizon `T_t > t`. -/
noncomputable def boundedReachableGluedU
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSet p u₀))
    (hne : (reachableClassicalHorizonSet p u₀).Nonempty) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if h : 0 < t ∧ t < finiteMaximalReachableHorizon p u₀ then
      (pickReachableAboveData hbdd hne h.2).u t x
    else 0
/-- Glued `v` for the bounded reachable-horizon case, using the same chosen
witness as `boundedReachableGluedU`. -/
noncomputable def boundedReachableGluedV
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSet p u₀))
    (hne : (reachableClassicalHorizonSet p u₀).Nonempty) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if h : 0 < t ∧ t < finiteMaximalReachableHorizon p u₀ then
      (pickReachableAboveData hbdd hne h.2).v t x
    else 0
/-- A finite-horizon solution is pointwise bounded from above before `T`. -/
def PointwiseBoundedBefore
    (T : ℝ) (u : ℝ → intervalDomain.Point → ℝ) : Prop :=
  ∃ M, ∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside → u t x ≤ M
/-- On a finite horizon, the concrete sup norm controls point values of the
solution.  For the current interval-domain formal interface this is a separate
spatial-regularity input: `intervalDomainClassicalRegularity` only controls the
time trace of the sup norm, not spatial continuity/boundedness of `u t`. -/
def SupNormControlsPointwiseBefore
    (T : ℝ) (u : ℝ → intervalDomain.Point → ℝ) : Prop :=
  ∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
    u t x ≤ intervalDomain.supNorm (u t)
end Chemotaxis.IntervalDomainExistence
end
end


