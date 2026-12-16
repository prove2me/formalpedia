-- Prove2me | Definitions.hex_f2.hex_42.Def_Chemotaxis_Paper2_IntervalMildToClassical
-- name    : Chemotaxis_Paper2_IntervalMildToClassical
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:50:53.493053+00:00
-- url     : https://prove2.me/theorems/f242ab39-b972-57d8-a9c1-fed64b44898f
-- title:
--   Neumann Chemical Concentration and Remaining Classical Regularity on the Unit Interval
-- statement:
--   Let $I=[0,1]$ have its usual topology and extend functions on $I$ by zero to $\mathbb R$ when taking derivatives of their extensions. The parameters consist of a positive integer $N$ and real numbers $\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta$ with $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$. For a function $w$ on $I$, let $\widehat a_k[w]$ be the normalized Neumann cosine coefficient of $\nu w^\gamma$. The coefficient of a function $f$ is $\int_0^1 f(x)\,dx$ for $k=0$ and $2\int_0^1 f(x)\cos(k\pi x)\,dx$ for $k\ge 1$. The chemical concentration associated with a trajectory $u$ is defined by applying the Neumann resolvent at each time.
--
--   $$
--   v(t,x)=\sum_{k=0}^{\infty}\frac{\widehat a_k[u(t,\cdot)]}{\mu+(k\pi)^2}\cos(k\pi x),\qquad x\in[0,1].
--   $$
--
--   The auxiliary facts state that cosine coefficients depend only on values on $I$, that all source coefficients vanish for $w=0$, and that the source coefficients are square summable whenever the extension of $w$ is continuous on $I$. The real resolved coefficient is the source coefficient divided by $\mu+(k\pi)^2$. For a fixed $w$, if a continuous nonnegative function on $\mathbb R$ has square summable cosine coefficients agreeing with those of $\nu w^\gamma$ for every mode, the resolvent of $w$ is nonnegative at every point of $I$. In particular, if for every $t$ with $0<t\le T$ the slice $u(t,\cdot)$ is continuous and nonnegative on $I$, then
--
--   $$
--   v(t,x)\ge 0\qquad\text{for every }t\text{ with }0<t\le T\text{ and every }x\in[0,1].
--   $$
--
--   The mild solution data comprise an initial profile $u_0$ on $I$, positive numbers $T$ and $M$, and a jointly measurable real trajectory on $\mathbb R\times I$ satisfying the interval mild solution condition with initial profile $u_0$. For every $t$ with $0<t\le T$, its spatial slice is continuous and satisfies $|u(t,x)|\le M$, $u(t,x)\ge 0$, and $u(t,x)>0$ at every $x\in I$.
--
--   The remaining regularity conditions require that for each $t\in(0,T)$ the zero extension of $v(t,\cdot)$ be $C^2$ on $(0,1)$ and $C^2$ on $[0,1]$ in the sense of regularity on a closed set. Its ordinary spatial derivative must vanish at both endpoints, and the derivative must tend to zero as $x\to0^+$ and as $x\to1^-$. For each $x\in I$, both time slices must be differentiable at every $t\in(0,T)$ with derivatives continuous on $(0,T)$. Both time derivatives must also be jointly continuous on $(0,T)\times(0,1)$ and on $(0,T)\times I$. The functions $u$ and $v$ themselves must be jointly continuous on $(0,T)\times I$.
--
--   The resolvent definition assigns a chemical profile to each density slice, and the auxiliary positivity statement ensures nonnegativity of that profile up to the spatial endpoints under the stated slice assumptions. The regularity conditions specify the chemical spatial and Neumann data and the temporal and joint continuity requirements for the passage to classical regularity after the spatial regularity and Neumann data of $u$ have been supplied separately.
-- source:
--   Chemotaxis/Paper2/IntervalMildToClassical.lean, lines 49-605, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalMildToClassical
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.Paper2
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalCosineCoeffDecay
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.CosineSpectrum
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical concentration v(t) := resolver(u(t)) for the mild solution. -/
noncomputable def mildChemicalConcentration (p : CM2Params)
    (u : ℝ -> intervalDomainPoint -> ℝ) (t : ℝ) : intervalDomainPoint -> ℝ :=
  intervalNeumannResolverR p (u t)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- v(t,x) >= 0 when u(t) >= 0: resolver preserves nonnegativity. -/
theorem mildChemical_nonneg (p : CM2Params) {T : ℝ}
    {u : ℝ -> intervalDomainPoint -> ℝ}
    (hu_nonneg : ∀ t, 0 < t -> t ≤ T -> ∀ x, 0 ≤ u t x)
    (hu_cont : HasContinuousSlices T u)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    0 ≤ mildChemicalConcentration p u t x := by
  unfold mildChemicalConcentration
  have hw_cont : Continuous (u t) := hu_cont t ht htT
  have hw_nonneg : ∀ y : intervalDomainPoint, 0 ≤ u t y := hu_nonneg t ht htT
  have hcont_on : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift (u t)) = u t := by
      ext ⟨x, hx⟩
      simp [Set.domRestrict, intervalDomainLift, hx]
    rw [this]
    exact hw_cont
  have hcont_src : Continuous
      (fun y : intervalDomainPoint ↦ p.ν * (u t y) ^ p.γ) :=
    continuous_const.mul (hw_cont.rpow_const (fun y ↦ Or.inr p.hγ.le))
  set clip : ℝ -> intervalDomainPoint := fun x ↦
    ⟨max 0 (min x 1), le_max_left 0 _,
      max_le (by norm_num) (min_le_right x 1)⟩
  have hclip_cont : Continuous clip :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_id.min continuous_const)) _
  set f : ℝ -> ℝ :=
    (fun y : intervalDomainPoint ↦ p.ν * (u t y) ^ p.γ) ∘ clip
  have hf_cont : Continuous f := hcont_src.comp hclip_cont
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦
    mul_nonneg p.hν.le (Real.rpow_nonneg (hw_nonneg _) _)
  have hf_coeff : ∀ k, cosineCoeffs f k =
      (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    have hsrc_eq :
        (intervalNeumannResolverSourceCoeff p (u t) k).re =
        cosineCoeffs (fun x ↦ p.ν * intervalDomainLift (u t) x ^ p.γ) k := by
      simp [cosineCoeffs, intervalNeumannResolverSourceCoeff,
        Complex.ofReal_re]
    rw [hsrc_eq]
    exact cosineCoeffs_congr_on_Icc (fun x hx ↦ by
      simp only [f, Function.comp, clip]
      have hclip_eq : max 0 (min x 1) = x := by
        rw [min_eq_left hx.2, max_eq_right hx.1]
      simp only [hclip_eq, intervalDomainLift,
        dif_pos (Set.mem_Icc.mpr hx)]) k
  open Chemotaxis.IntervalResolverWeakBounds in
  have ha_sq : Summable (fun k ↦ (cosineCoeffs f k) ^ 2) := by
    have h := resolverSourceCoeff_re_sq_summable_of_continuousOn p hcont_on
    simp only [intervalNeumannResolverSourceCoeff_zero, sub_zero] at h
    exact h.congr (fun k ↦ by rw [hf_coeff])
  open Chemotaxis.IntervalResolverPositivity in
  exact intervalNeumannResolverR_nonneg_of_nonneg_source
    hf_cont hf_nonneg hf_coeff ha_sq x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The remaining regularity frontier after `HasRestartCosineRepresentations`
has supplied the mild solution's spatial `C²` regularity and genuine Neumann
data.

The restart-cosine bootstrap discharges the `u` half of conjuncts (3), (6), and
(7) of `intervalDomainClassicalRegularity`.  The fields below are exactly the
pieces still not supplied by that bootstrap: sup-norm monotonicity, the `v`
spatial/Neumann package, time regularity, and joint slab continuity. -/
structure GradientMildClassicalRegularityCriterionData
    (p : CM2Params) {u₀ : intervalDomainPoint -> ℝ}
    (D : GradientMildSolutionData p u₀) : Prop where
  vSpatialInterior :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T ->
      ContDiffOn ℝ 2
        (intervalDomainLift (mildChemicalConcentration p D.u t))
        (Set.Ioo (0 : ℝ) 1)
  timeSlices :
    ∀ x : intervalDomainPoint,
      ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T ->
        (DifferentiableAt ℝ (fun s : ℝ => D.u s x) t ∧
            DifferentiableAt ℝ
              (fun s : ℝ => mildChemicalConcentration p D.u s x) t) ∧
          (ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => D.u r x) s)
              (Set.Ioo (0 : ℝ) D.T) ∧
            ContinuousOn
              (fun s : ℝ =>
                deriv (fun r : ℝ => mildChemicalConcentration p D.u r x) s)
              (Set.Ioo (0 : ℝ) D.T))
  jointTimeDerivInterior :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (D.u s) x) t))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv
              (fun s : ℝ =>
                intervalDomainLift (mildChemicalConcentration p D.u s) x) t))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Ioo (0 : ℝ) 1)
  vNeumannLimits :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T ->
      Filter.Tendsto
          (deriv (intervalDomainLift (mildChemicalConcentration p D.u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto
          (deriv (intervalDomainLift (mildChemicalConcentration p D.u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)
  vClosedSpatial :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T ->
      ContDiffOn ℝ 2
          (intervalDomainLift (mildChemicalConcentration p D.u t))
          (Set.Icc (0 : ℝ) 1) ∧
        deriv (intervalDomainLift (mildChemicalConcentration p D.u t)) 0 = 0 ∧
        deriv (intervalDomainLift (mildChemicalConcentration p D.u t)) 1 = 0
  jointTimeDerivClosed :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (D.u s) x) t))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv
              (fun s : ℝ =>
                intervalDomainLift (mildChemicalConcentration p D.u s) x) t))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1)
  jointSolutionClosed :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            intervalDomainLift (mildChemicalConcentration p D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1)
end Chemotaxis.IntervalMildToClassical
end


