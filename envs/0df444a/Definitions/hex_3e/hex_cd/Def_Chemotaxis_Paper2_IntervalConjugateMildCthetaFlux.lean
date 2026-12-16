-- Prove2me | Definitions.hex_3e.hex_cd.Def_Chemotaxis_Paper2_IntervalConjugateMildCthetaFlux
-- name    : Chemotaxis_Paper2_IntervalConjugateMildCthetaFlux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:40:11.163891+00:00
-- url     : https://prove2.me/theorems/3ecd0a2d-992d-5345-9d41-e4f3377a6f09
-- title:
--   Uniform spatial Hölder regularity of the chemotactic flux
-- statement:
--   Suppose the initial lift of the conjugate mild solution is bounded in absolute value by $M$ and almost everywhere strongly measurable for the interval measure. On each positive-time slab $[\tau,T]$ with $\tau>0$, the chemotactic flux has a common spatial Hölder modulus of small positive exponent. With $\theta$ denoting the exponent, the estimate has the form
--   $$
--   |Q(t,x)-Q(t,y)|\le C|x-y|^\theta
--   $$
--   for all times in the slab and spatial points in the interval, with $C$ independent of the time slice.
--
--   This supplies spatial control of the chemotactic flux that is uniform away from the initial time.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateMildCthetaFlux.lean, lines 26-133, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1d.hex_c6.Def_Chemotaxis_Paper2_IntervalChemFluxHolderCriterion
import Definitions.hex_07.hex_ca.Def_Chemotaxis_Paper2_IntervalConjugateMildHolderBootstrap
import Definitions.hex_f2.hex_42.Def_Chemotaxis_Paper2_IntervalMildToClassical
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
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On every positive time slab, the faithful conjugate mild solution's
chemotaxis flux has a uniform small-exponent spatial Holder modulus. -/
theorem conjugateMild_chemFlux_positiveTime_holder
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionData p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {θ τ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < (1 / 2 : ℝ)) (hτ : 0 < τ) :
    ∃ HQ : ℝ, 0 ≤ HQ ∧ ∀ s ∈ Set.Icc τ D.T,
      ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        |chemFluxLifted p (D.u s) a - chemFluxLifted p (D.u s) b| ≤
          HQ * |a - b| ^ θ := by
  have hθ1 : θ < 1 := by linarith
  obtain ⟨Hu, hHu, hu_holder⟩ :=
    conjugateMild_positiveTime_holder D hu₀ hu₀_meas hθ0 hθ1 hτ
  set G : ℝ := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * D.M ^ p.γ)) with hG
  set Hg : ℝ := (2 : ℝ) ^ (1 - θ) *
      Real.sqrt (∑' k : ℕ,
        (Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverGradHolderWeight
          p θ k) ^ 2) *
        (2 * (p.ν * D.M ^ p.γ)) with hHg
  set HQ : ℝ := Hu * G + D.M * Hg + D.M * G * p.β * G with hHQdef
  have hGnn : 0 ≤ G := by
    rw [hG]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _)))
  have hHgnn : 0 ≤ Hg := by
    rw [hHg]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _)))
  have hHQnn : 0 ≤ HQ := by
    rw [hHQdef]
    exact add_nonneg
      (add_nonneg (mul_nonneg hHu hGnn) (mul_nonneg D.hM.le hHgnn))
      (mul_nonneg (mul_nonneg (mul_nonneg D.hM.le hGnn) p.hβ) hGnn)
  refine ⟨HQ, hHQnn, ?_⟩
  intro s hs a b ha hb
  have hs0 : 0 < s := lt_of_lt_of_le hτ hs.1
  have hUcont : ContinuousOn (intervalDomainLift (D.u s)) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1)
        (intervalDomainLift (D.u s)) = D.u s := by
      ext ⟨y, hy⟩
      simp [Set.domRestrict, intervalDomainLift, hy]
    rw [heq]
    exact D.hcont s hs0 hs.2
  have hlb : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ intervalDomainLift (D.u s) y := by
    intro y hy
    simpa [intervalDomainLift, hy] using D.hnonneg s hs0 hs.2 ⟨y, hy⟩
  have hub : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (D.u s) y ≤ D.M := by
    intro y hy
    have h := D.hbound s hs0 hs.2 ⟨y, hy⟩
    simpa [intervalDomainLift, hy] using (abs_le.mp h).2
  have hu_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift (D.u s) y| ≤ D.M := by
    intro y hy
    simpa [intervalDomainLift, hy] using D.hbound s hs0 hs.2 ⟨y, hy⟩
  have hg_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |resolverGradReal p (D.u s) y| ≤ G := by
    intro y hy
    rw [hG]
    exact Chemotaxis.IntervalResolverWeakBounds.resolverGrad_sup_le_of_bounded
      p hUcont hlb hub hy
  have hR_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p (D.u s)) y := by
    intro y hy
    have h := Chemotaxis.IntervalMildToClassical.mildChemical_nonneg
      (T := D.T) p (u := D.u) D.hnonneg D.hcont hs0 hs.2 ⟨y, hy⟩
    simpa [Chemotaxis.IntervalMildToClassical.mildChemicalConcentration,
      intervalDomainLift, hy] using h
  have hu_holder_lift : ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        |intervalDomainLift (D.u s) x - intervalDomainLift (D.u s) y| ≤
          Hu * |x - y| ^ θ := by
    intro x y hx hy
    simpa [intervalDomainLift, hx, hy] using
      hu_holder s hs ⟨x, hx⟩ ⟨y, hy⟩
  have hg_holder : ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        |resolverGradReal p (D.u s) x - resolverGradReal p (D.u s) y| ≤
          Hg * |x - y| ^ θ := by
    intro x y hx hy
    rw [hHg]
    exact Chemotaxis.IntervalResolverWeakBounds.resolverGradReal_holder_Icc_of_bounded_smallTheta
      p hθ0 hθhalf hUcont hlb hub hx hy
  have hR_holder : ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        |intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p (D.u s)) x -
            intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p (D.u s)) y| ≤
          G * |x - y| ^ θ := by
    intro x y hx hy
    rw [hG]
    exact Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverR_lift_holder_Icc_of_bounded
      p hθ0 hθ1.le hUcont hlb hub hx hy
  rw [hHQdef]
  exact chemFluxLifted_holder_of_component_holder
    (p := p) (w := D.u s) (θ := θ) (U := D.M) (G := G)
    (Hu := Hu) (Hg := Hg) (Hv := G)
    D.hM.le hGnn hHu hHgnn hu_bound hg_bound hR_nonneg
    hu_holder_lift hg_holder hR_holder a b ha hb
end
end Chemotaxis.Paper2
end


