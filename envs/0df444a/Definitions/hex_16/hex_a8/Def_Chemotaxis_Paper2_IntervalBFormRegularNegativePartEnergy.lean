-- Prove2me | Definitions.hex_16.hex_a8.Def_Chemotaxis_Paper2_IntervalBFormRegularNegativePartEnergy
-- name    : Chemotaxis_Paper2_IntervalBFormRegularNegativePartEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:55.701925+00:00
-- url     : https://prove2.me/theorems/16a81dd1-3127-523b-844e-367ed2147a36
-- title:
--   Conditional semigroup weak formulation and negative-part energy inequality
-- statement:
--   The bundle introduces a conditional weak-form property for a trajectory with prescribed initial datum on $[0,1]$ and time horizon $T$. If the trajectory satisfies the truncated conjugate mild equation, then for each $0<t\le T$ the property requires the weak identity with $-u_-(t,\cdot)$ whenever fixed-lag Neumann duality for that same test holds for every $s$ with $0<s<t$. Separate regular energy data prescribe the negative-part chain rule and bounds, including vanishing of the spatial derivative of the negative part almost everywhere on the positive set at every $0<t\le T$. Given these data and the weak identity at such a time, the auxiliary estimate is
--   $$
--   \frac{1}{2}E'(t)\le \ell E(t),\qquad E(t)=\int_0^1 u_-(t,x)^2\,dx.
--   $$
--   Here $E'$ is the time derivative quantity supplied by the energy data and $\ell$ is their bound coefficient.
--
--   The conditional property isolates the passage from the mild equation to the single weak test after the earlier-time flux dualities have been supplied. The auxiliary estimate converts that weak identity and the separate energy data into a scalar differential inequality at the specified positive time.
-- source:
--   Chemotaxis/Paper2/IntervalBFormRegularNegativePartEnergy.lean, lines 17-117, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_53.hex_32.Def_Chemotaxis_Paper2_IntervalBFormMildToWeak
import Definitions.hex_ef.hex_37.Def_Chemotaxis_Paper2_IntervalBFormNegativePartEnergy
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology Set MeasureTheory
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalMeasure intervalDomainPoint)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Remaining semigroup weak identity after the concrete regular B_N identity
has been supplied for the single negative-part test at time `t`. -/
def NegativePartMildSemigroupWeakAfterFluxTestDuality
    (p : CM2Params) (T : ℝ) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  TruncatedConjugateMildSolution p T u₀ u →
    ∀ t, 0 < t → t ≤ T →
      (∀ s, 0 < s → s < t →
        TruncatedBNDualityForTestAt p u t s (negativePartTest u t)) →
        NegativePartWeakTestIdentityAt p u t
/-- Standard chain-rule and bound data after inserting the single test
`φ = -u_-`.  The weak identity itself is supplied separately by the regular
mild-to-weak bridge above. -/
structure NegativePartEnergyEstimateRegularData
    (p : CM2Params) (T : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (ell : ℝ) (E' : ℝ → ℝ) : Prop where
  neg_deriv_zero_on_pos :
    ∀ t, 0 < t → t ≤ T →
      ∀ᵐ x ∂ intervalMeasure 1,
        0 < intervalDomainLift (u t) x →
          deriv (negativePartLift (u t)) x = 0
  time_chain :
    ∀ t, 0 < t → t ≤ T →
      (∫ x,
          intervalDomainLift
              (fun z : intervalDomainPoint =>
                intervalDomain.timeDeriv u t z) x * negativePartTest u t x
          ∂ intervalMeasure 1)
        = (1 / 2 : ℝ) * E' t
  diffusion_chain :
    ∀ t, 0 < t → t ≤ T →
      (∫ x,
          deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
          ∂ intervalMeasure 1)
        = negativePartDissipation u t
  diffusion_nonneg :
    ∀ t, 0 < t → t ≤ T → 0 ≤ negativePartDissipation u t
  reaction_bound :
    ∀ t, 0 < t → t ≤ T →
      (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1)
        ≤ ell * negativePartEnergy u t
theorem negativePart_half_energy_deriv_le_regular
    {p : CM2Params} {T ell : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ} {E' : ℝ → ℝ}
    (H : NegativePartEnergyEstimateRegularData p T u ell E')
    {t : ℝ} (hweakTest : NegativePartWeakTestIdentityAt p u t)
    (ht : 0 < t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * E' t ≤ ell * negativePartEnergy u t := by
  have htest := hweakTest
  have hchem_neg :
      (∫ x,
        truncatedChemFluxLifted p (u t) x
          * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1) = 0 := by
    refine truncatedChemFluxLifted_mul_negDeriv_integral_eq_zero
      (p := p) (w := u t)
      (duNeg := fun x => deriv (negativePartTest u t) x) ?_
    filter_upwards [H.neg_deriv_zero_on_pos t ht htT] with x hx hpos
    change deriv (-negativePartLift (u t)) x = 0
    rw [deriv.neg]
    simp [hx hpos]
  have hmain :
      (1 / 2 : ℝ) * E' t + negativePartDissipation u t
        =
      (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1) := by
    calc
      (1 / 2 : ℝ) * E' t + negativePartDissipation u t
          =
        (∫ x,
            intervalDomainLift
                (fun z : intervalDomainPoint =>
                  intervalDomain.timeDeriv u t z) x * negativePartTest u t x
            ∂ intervalMeasure 1)
          + (∫ x,
              deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
              ∂ intervalMeasure 1) := by
            rw [H.time_chain t ht htT, H.diffusion_chain t ht htT]
      _ =
          p.χ₀ *
            (∫ x,
              truncatedChemFluxLifted p (u t) x
                * deriv (negativePartTest u t) x
              ∂ intervalMeasure 1)
          + (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
              ∂ intervalMeasure 1) := htest
      _ = (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
              ∂ intervalMeasure 1) := by
            simp [hchem_neg]
  calc
    (1 / 2 : ℝ) * E' t
        ≤ (1 / 2 : ℝ) * E' t + negativePartDissipation u t := by
          linarith [H.diffusion_nonneg t ht htT]
    _ = (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1) := hmain
    _ ≤ ell * negativePartEnergy u t := H.reaction_bound t ht htT
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


