-- Prove2me | Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
-- name    : Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:58:04.688904+00:00
-- url     : https://prove2.me/theorems/4a8d0e4f-3613-5cf2-965c-723a29d115bd
-- title:
--   Full Neumann modal Duhamel formula
-- statement:
--   For the classical chemotaxis system on $[0,1]$ in the Neumann cosine basis, the constant equilibrium has coefficient $u_*\delta_{k0}$. Let $c_k(t)=\widehat u_k(t)-u_*\delta_{k0}$, let $\lambda_k=(k\pi)^2$, and let $\sigma_k$ be the full linearized growth rate. The nonlinear residual is $R_k=F_k-(\lambda_k+\sigma_k)c_k$, where $F_k$ is the full modal source. It is exactly the sum of the logistic remainder after removing $-a\alpha c_k$ and the chemotactic remainder after removing the full linear chemotactic multiplier. The chemotactic remainder vanishes at $k=0$, and $\lambda_k u_*\delta_{k0}=0$ for every $k$. For each $k\in\mathbb N$, a classical solution satisfies $c_k'=\sigma_kc_k+R_k$ at $0<t<T$. The remainder is continuous on every $[s,r]$ with $0<s\le r<T$. For every restart time $0<s\le t<T$,
--
--   $$
--   c_k(t)=e^{(t-s)\sigma_k}c_k(s)+\int_s^t e^{(t-\xi)\sigma_k}R_k(\xi)\,d\xi.
--   $$
--
--   This formula puts the entire diagonal linearized evolution in the exponential and leaves the exact logistic and chemotactic remainders as modal forcing.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFullModeDuhamel.lean, lines 27-197, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_91.hex_1c.Def_Chemotaxis_PDE_Interval_SectorialOperator
import Definitions.hex_d3.hex_22.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestart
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateCosineSeries
noncomputable section
/-- Cosine coefficient of the constant equilibrium profile. -/
def paper3EquilibriumCosineCoeff (uStar : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then uStar else 0
/-- Perturbation coefficient `uhat_k-uStar*delta_{k0}`. -/
def paper3PerturbationCoeffM
    (u : ℝ → intervalDomainPoint → ℝ) (uStar : ℝ)
    (t : ℝ) (k : ℕ) : ℝ :=
  solutionCoeffM u t k - paper3EquilibriumCosineCoeff uStar k
/-- Exact nonlinear residual after subtracting the full diagonalized linear
growth `sigma_k` from the faithful modal PDE. -/
def paper3FullModeNonlinearRemainderCoeffM
    (p : CM2Params) (uStar vStar : ℝ)
    (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  sourceCoeffM p u v t k -
    (unitIntervalCosineEigenvalue k +
      unitIntervalLinearizedGrowth p uStar vStar k) *
        paper3PerturbationCoeffM u uStar t k
/-- Modal logistic remainder after extracting `-a*alpha`. -/
def paper3LogisticRemainderCoeffM
    (p : CM2Params) (uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (logisticLiftedM p (u t)) k +
    p.a * p.α * paper3PerturbationCoeffM u uStar t k
/-- Modal chemotaxis remainder after subtracting the complete eliminated
linear chemotaxis multiplier. -/
def paper3ChemotaxisRemainderCoeffM
    (p : CM2Params) (uStar vStar : ℝ)
    (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  -p.χ₀ * (((k : ℝ) * Real.pi) *
      intervalSineInner (intervalFluxM p (u t) (v t)) k) -
    (unitIntervalCosineEigenvalue k +
      unitIntervalLinearizedGrowth p uStar vStar k + p.a * p.α) *
        paper3PerturbationCoeffM u uStar t k
/-- Exact separation of the full residual into chemotaxis and logistic
remainders.  Quadratic estimates may therefore be proved for the two physical
mechanisms independently. -/
theorem paper3FullModeNonlinearRemainderCoeffM_eq_parts
    (p : CM2Params) (uStar vStar : ℝ)
    (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) :
    paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v t k =
      paper3ChemotaxisRemainderCoeffM
          p uStar vStar u v t k +
        paper3LogisticRemainderCoeffM p uStar u t k := by
  simp only [paper3FullModeNonlinearRemainderCoeffM,
    paper3ChemotaxisRemainderCoeffM,
    paper3LogisticRemainderCoeffM, sourceCoeffM]
  ring
/-- Chemotaxis contributes neither forcing nor a linear correction to the
zeroth mode. -/
@[simp] theorem paper3ChemotaxisRemainderCoeffM_zero
    (p : CM2Params) (uStar vStar : ℝ)
    (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) :
    paper3ChemotaxisRemainderCoeffM p uStar vStar u v t 0 = 0 := by
  simp [paper3ChemotaxisRemainderCoeffM,
    unitIntervalCosineEigenvalue, unitIntervalLinearizedGrowth,
    unitIntervalNeumannSpectrum_hasNeumannSpectrum.zero_eigenvalue, sigma]
lemma unitIntervalCosineEigenvalue_mul_equilibriumCoeff
    (uStar : ℝ) (k : ℕ) :
    unitIntervalCosineEigenvalue k *
      paper3EquilibriumCosineCoeff uStar k = 0 := by
  by_cases hk : k = 0
  · subst k
    simp [paper3EquilibriumCosineCoeff, unitIntervalCosineEigenvalue]
  · simp [paper3EquilibriumCosineCoeff, hk]
/-- Every faithful classical perturbation coefficient solves the exact full
linearized scalar ODE `c'=sigma_k*c+R_k`. -/
theorem paper3PerturbationCoeffM_hasDerivAt_full
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (k : ℕ) :
    HasDerivAt (fun s => paper3PerturbationCoeffM u uStar s k)
      (unitIntervalLinearizedGrowth p uStar vStar k *
          paper3PerturbationCoeffM u uStar t k +
        paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t k) t := by
  have hmode := solutionCoeffM_hasDerivAt_pde hsol ht0 htT k
  have hder := hmode.sub_const (paper3EquilibriumCosineCoeff uStar k)
  refine hder.congr_deriv ?_
  simp only [paper3FullModeNonlinearRemainderCoeffM,
    paper3PerturbationCoeffM]
  have heqzero := unitIntervalCosineEigenvalue_mul_equilibriumCoeff uStar k
  ring_nf at heqzero ⊢
  linarith
/-- The full nonlinear remainder coefficient is continuous on each compact
positive-time window. -/
theorem paper3FullModeNonlinearRemainderCoeffM_continuousOn
    {p : CM2Params} {T a b uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) (k : ℕ) :
    ContinuousOn
      (fun s => paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s k) (Set.Icc a b) := by
  have hsrc := sourceCoeffM_continuousOn hsol ha hab hbT k
  have hc := solutionCoeffM_continuousOn hsol ha hab hbT k
  have hpert : ContinuousOn
      (fun s => paper3PerturbationCoeffM u uStar s k) (Set.Icc a b) :=
    hc.sub continuousOn_const
  exact hsrc.sub (continuousOn_const.mul hpert)
/-- Exact restart-time variation-of-constants formula with the complete modal
multiplier `sigma_k`. -/
theorem paper3PerturbationCoeffM_full_restart
    {p : CM2Params} {T a t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T) (k : ℕ) :
    paper3PerturbationCoeffM u uStar t k =
      Real.exp ((t - a) *
          unitIntervalLinearizedGrowth p uStar vStar k) *
        paper3PerturbationCoeffM u uStar a k +
      ∫ s in a..t,
        Real.exp ((t - s) *
          unitIntervalLinearizedGrowth p uStar vStar k) *
            paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s k := by
  let growth : ℝ := unitIntervalLinearizedGrowth p uStar vStar k
  let c : ℝ → ℝ := fun s => paper3PerturbationCoeffM u uStar s k
  let rem : ℝ → ℝ := fun s =>
    paper3FullModeNonlinearRemainderCoeffM p uStar vStar u v s k
  let G : ℝ → ℝ := fun s => Real.exp ((t - s) * growth) * c s
  have hccont : ContinuousOn c (Set.Icc a t) := by
    have hc := solutionCoeffM_continuousOn hsol ha hat htT k
    exact hc.sub continuousOn_const
  have hremcont : ContinuousOn rem (Set.Icc a t) := by
    simpa [rem] using
      paper3FullModeNonlinearRemainderCoeffM_continuousOn
        hsol ha hat htT k
  have hGcont : ContinuousOn G (Set.Icc a t) := by
    have hexp : Continuous
        (fun s : ℝ => Real.exp ((t - s) * growth)) := by fun_prop
    exact hexp.continuousOn.mul hccont
  have hderiv : ∀ s ∈ Set.Ioo a t,
      HasDerivAt G (Real.exp ((t - s) * growth) * rem s) s := by
    intro s hs
    have hs0 : 0 < s := lt_trans ha hs.1
    have hsT : s < T := lt_trans hs.2 htT
    have hcder := paper3PerturbationCoeffM_hasDerivAt_full
      (uStar := uStar) (vStar := vStar) hsol hs0 hsT k
    have harg : HasDerivAt (fun r : ℝ => (t - r) * growth) (-growth) s := by
      refine (((hasDerivAt_const s t).sub (hasDerivAt_id s)).mul_const growth).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun r : ℝ => Real.exp ((t - r) * growth))
        (Real.exp ((t - s) * growth) * (-growth)) s := harg.exp
    have hprod := hexp.mul hcder
    refine hprod.congr_deriv ?_
    dsimp [c, rem, growth]
    ring
  have hint : IntervalIntegrable
      (fun s => Real.exp ((t - s) * growth) * rem s) volume a t := by
    have hexp : Continuous
        (fun s : ℝ => Real.exp ((t - s) * growth)) := by fun_prop
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hat]
    exact hexp.continuousOn.mul hremcont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hat hGcont hderiv hint
  dsimp [G, c, rem, growth] at hFTC ⊢
  rw [hFTC]
  simp
end
end Chemotaxis.Paper3
end


