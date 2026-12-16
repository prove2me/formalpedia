-- Prove2me | Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:55.256703+00:00
-- url     : https://prove2.me/theorems/a2ac8fd2-5731-5054-9d89-0f44b400de64
-- title:
--   Endpoint derivatives and interior agreement on the unit interval
-- statement:
--   Let $g$ be any real-valued function on $[0,1]$ and let $\widetilde g$ denote its lift to $\mathbb R$. With the convention that the ordinary derivative is zero where differentiability fails, the endpoint identities are
--   $$
--   (\widetilde g)'(0)=(\widetilde g)'(1)=0.
--   $$
--   If $\widetilde g$ agrees on $[0,1]$ with the full Neumann heat propagator $S_t f$, then
--   $$
--   (\widetilde g)'(x)=(S_t f)'(x)\qquad\text{for every }x\in(0,1).
--   $$
--
--   These auxiliary facts separate the endpoint identities for the lift from the identification of its derivative in the open interval. The endpoint identities alone do not assert differentiability there.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelBoundaryRegularity.lean, lines 44-121, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalDomain Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomainRegularityBootstrap
/-- The ordinary lift derivative vanishes at the left endpoint, for any `g`. -/
theorem deriv_intervalDomainLift_eq_zero_at_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) (0 : ℝ)
  · have hev0 : intervalDomainLift g =ᶠ[nhdsWithin (0 : ℝ) (Set.Iio 0)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxlt : x < 0 := hx
      simp only [intervalDomainLift]
      rw [dif_neg (fun h => absurd h.1 (not_le.mpr hxlt))]
    have hval : intervalDomainLift g (0 : ℝ) = 0 := by
      have hL : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 0) :=
        (Filter.tendsto_congr' hev0).mpr tendsto_const_nhds
      have hC : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 (intervalDomainLift g 0)) :=
        hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hC hL
    have h2 : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (c := (0 : ℝ)) (s := Set.Iio (0 : ℝ)) (x :=
        (0 : ℝ))).congr_of_eventuallyEq
        hev0 hval
    have h1 : HasDerivWithinAt (intervalDomainLift g)
        (deriv (intervalDomainLift g) 0) (Set.Iio 0) 0 :=
      hdiff.hasDerivAt.hasDerivWithinAt
    exact (uniqueDiffWithinAt_Iio 0).eq_deriv _ h1 h2
  · exact deriv_zero_of_not_differentiableAt hdiff
/-- The ordinary lift derivative vanishes at the right endpoint, for any `g`. -/
theorem deriv_intervalDomainLift_eq_zero_at_one (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) (1 : ℝ)
  · have hev1 : intervalDomainLift g =ᶠ[nhdsWithin (1 : ℝ) (Set.Ioi 1)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxgt : 1 < x := hx
      simp only [intervalDomainLift]
      rw [dif_neg (fun h => absurd h.2 (not_le.mpr hxgt))]
    have hval : intervalDomainLift g (1 : ℝ) = 0 := by
      have hL : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (𝓝 0) :=
        (Filter.tendsto_congr' hev1).mpr tendsto_const_nhds
      have hC : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (𝓝 (intervalDomainLift g 1)) :=
        hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hC hL
    have h2 : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (c := (0 : ℝ)) (s := Set.Ioi (1 : ℝ)) (x :=
        (1 : ℝ))).congr_of_eventuallyEq
        hev1 hval
    have h1 : HasDerivWithinAt (intervalDomainLift g)
        (deriv (intervalDomainLift g) 1) (Set.Ioi 1) 1 :=
      hdiff.hasDerivAt.hasDerivWithinAt
    exact (uniqueDiffWithinAt_Ioi 1).eq_deriv _ h1 h2
  · exact deriv_zero_of_not_differentiableAt hdiff
/-- On the open interior, the first lift derivative agrees with `deriv S`. -/
theorem deriv_intervalDomainLift_eqOn_Ioo_of_semigroup
    {t : ℝ} {f : ℝ → ℝ}
    {g : intervalDomainPoint → ℝ}
    (hg : Set.EqOn (intervalDomainLift g)
      (fun x => intervalFullSemigroupOperator t f x) (Set.Icc (0 : ℝ) 1)) :
    Set.EqOn (deriv (intervalDomainLift g))
      (deriv (fun x => intervalFullSemigroupOperator t f x)) (Set.Ioo (0 : ℝ) 1) := by
  intro y hy
  have hev : intervalDomainLift g =ᶠ[𝓝 y]
      (fun x => intervalFullSemigroupOperator t f x) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
      (fun z hz => hg ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
  exact hev.deriv_eq
end Chemotaxis.IntervalFullKernelRegularity
end


