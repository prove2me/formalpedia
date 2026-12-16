-- Prove2me | Definitions.hex_f4.hex_ca.Def_Chemotaxis_Paper2_IntervalBFormSemigroupWeakDuhamel
-- name    : Chemotaxis_Paper2_IntervalBFormSemigroupWeakDuhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:10:47.471474+00:00
-- url     : https://prove2.me/theorems/f4ca41fd-9445-535a-879b-7124070e8332
-- title:
--   Neumann Duhamel terms and the negative-part tested weak equation
-- statement:
--   On $I=[0,1]$, let $S_N$ be the heat semigroup with homogeneous Neumann boundary conditions and let $B_N$ be its conjugate-kernel operator. The three mild contributions are the homogeneous heat evolution of the zero-extended initial profile $\widetilde u_0$, the chemotactic flux integral before multiplication by $-\chi_0$, and the ordinary logistic-source integral.
--   $$
--   S_N(t)\widetilde u_0,\qquad \int_0^t B_N(t-s)J_s\,ds,\qquad \int_0^t S_N(t-s)F_s\,ds.
--   $$
--   For an individual contribution $w$ tested against $\phi$, the weak expression is $\int_I \partial_t w(t,x)\phi(x)\,dx+\int_I \partial_x w(t,x)\partial_x\phi(x)\,dx$. For the trajectory itself, the weak left-hand side pairs its lifted time derivative with the negative-part test and the spatial derivative of its lifted slice with the derivative of that test. The flux and source endpoint terms are $\int_I J_t\partial_x\psi_t\,dx$ and $\int_I F_t\psi_t\,dx$, respectively. The auxiliary assumptions include a uniform $\tau^{-1/2}$ bound for the spatial gradient of $S_N(\tau)$ on $L^2(I)$ for $\tau>0$. They also specify convergence of the tested Duhamel averages over $[t,t+h]$, divided by $h$, as $h\downarrow0$, to the instantaneous source pairing for ordinary forcing and to the instantaneous flux pairing identified by restricted conjugate-kernel duality for divergence forcing. Each domination condition requires an integrable majorant on $[0,t]$ that bounds the absolute value of the spatially paired differentiation integrand for every $0<s<t$, with the flux integrand written in its restricted dual form.
--
--   The auxiliary assumptions, together with restricted conjugate-kernel duality at each relevant lag, are sufficient to obtain the negative-part tested weak equation from the mild formulation.
-- source:
--   Chemotaxis/Paper2/IntervalBFormSemigroupWeakDuhamel.lean, lines 39-244, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_16.hex_a8.Def_Chemotaxis_Paper2_IntervalBFormRegularNegativePartEnergy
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
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Homogeneous Neumann heat leg in the truncated mild formula. -/
def negativePartInitialHeatLeg
    (u₀ : intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  intervalFullSemigroupOperator t (intervalDomainLift u₀) x
/-- Chemotaxis B-form Duhamel leg before multiplying by `-χ₀`. -/
def negativePartChemotaxisDuhamelLeg
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    intervalConjugateKernelOperator (t - s)
      (truncatedChemFluxLifted p (u s)) x
/-- Ordinary logistic-source Duhamel leg. -/
def negativePartLogisticDuhamelLeg
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    intervalFullSemigroupOperator (t - s)
      (truncatedLogisticLifted p (u s)) x
/-- Tested weak contribution of one scalar-in-space leg. -/
def negativePartTestedLegWeakContribution
    (w : ℝ → ℝ → ℝ) (t : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ x, deriv (fun r : ℝ => w r x) t * φ x ∂ intervalMeasure 1)
    + (∫ x, deriv (w t) x * deriv φ x ∂ intervalMeasure 1)
/-- Left side of the negative-part tested weak PDE. -/
def negativePartTestedWeakLHS
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  (∫ x,
      intervalDomainLift
          (fun z : intervalDomainPoint =>
            intervalDomain.timeDeriv u t z) x * negativePartTest u t x
      ∂ intervalMeasure 1)
    + (∫ x,
        deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1)
/-- Chemotaxis endpoint term in the negative-part tested weak PDE. -/
def negativePartChemWeakTerm
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  ∫ x,
    truncatedChemFluxLifted p (u t) x * deriv (negativePartTest u t) x
    ∂ intervalMeasure 1
/-- Logistic endpoint term in the negative-part tested weak PDE. -/
def negativePartLogisticWeakTerm
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  ∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
    ∂ intervalMeasure 1
/-- SATISFIABLE standard heat-semigroup fact, currently a Mathlib/project gap:
`‖∂ₓ S_N(τ)f‖₂ ≤ C τ^{-1/2} ‖f‖₂` on the unit interval.

The `MemLp f 2` hypothesis is ESSENTIAL: without it the statement is FALSE.
For `f ∈ L¹ ∖ L²` (e.g. `x^{-2/3}`), Mathlib's `integral_undef` collapses the
RHS mass `√(∫ f² ∂μ)` to `0`, while `S_N(τ)f` is a genuine smooth heat image
with nonzero `n=1` spectral mode, so the LHS gradient `L²` norm is positive —
contradicting `LHS ≤ C·τ^{-1/2}·0`. (Refutation of the holds form was
formalized axiom-clean; the `L²`-restricted form below is the true, provable
estimate via the cosine→sine spectral chain + `λ e^{-2τλ} ≤ (2eτ)^{-1}`.) -/
def NeumannHeatGradientTMinusHalfBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ, 0 < τ → ∀ f : ℝ → ℝ, MemLp f 2 (intervalMeasure 1) →
      Real.sqrt
          (∫ x,
            (deriv (fun z : ℝ => intervalFullSemigroupOperator τ f z) x) ^ 2
            ∂ intervalMeasure 1)
        ≤ C * τ ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∫ x, (f x) ^ 2 ∂ intervalMeasure 1)
/-- SATISFIABLE standard endpoint fact for ordinary `L²` Duhamel forcing at
Lebesgue points. -/
def HeatDuhamelEndpointLebesguePointFact
    (F : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  Tendsto
    (fun h : ℝ =>
      h⁻¹ *
        ∫ s in t..(t + h),
          (∫ x,
            intervalFullSemigroupOperator (t + h - s) (F s) x * φ x
            ∂ intervalMeasure 1))
    (𝓝[>] (0 : ℝ))
    (𝓝 (∫ x, F t x * φ x ∂ intervalMeasure 1))
/-- SATISFIABLE standard endpoint fact for the `H^{-1}` divergence Duhamel
forcing, after restricted B_N duality identifies the endpoint pairing. -/
def ChemotaxisDuhamelEndpointLebesguePointFact
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  Tendsto
    (fun h : ℝ =>
      h⁻¹ *
        ∫ s in t..(t + h),
          (∫ x,
            intervalConjugateKernelOperator (t + h - s)
              (truncatedChemFluxLifted p (u s)) x * φ x
            ∂ intervalMeasure 1))
    (𝓝[>] (0 : ℝ))
    (𝓝 (-(∫ x, truncatedChemFluxLifted p (u t) x * deriv φ x
      ∂ intervalMeasure 1)))
/-- SATISFIABLE standard dominated-convergence majorant for ordinary Duhamel
weak differentiation.  The analytic proof uses the gradient bound above and
the integrability of `(t-s)^{-1/2}`. -/
def HeatDuhamelDCTDominatingFunction
    (F : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, IntegrableOn G (Set.Icc (0 : ℝ) t) volume ∧
    ∀ s, 0 < s → s < t →
      |∫ x,
        deriv (fun z : ℝ =>
          intervalFullSemigroupOperator (t - s) (F s) z) x * deriv φ x
        ∂ intervalMeasure 1| ≤ G s
/-- SATISFIABLE standard dominated-convergence majorant for the divergence
Duhamel leg, stated in the restricted-duality form actually used here. -/
def ChemotaxisDuhamelDCTDominatingFunction
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, IntegrableOn G (Set.Icc (0 : ℝ) t) volume ∧
    ∀ s, 0 < s → s < t →
      |∫ y,
        truncatedChemFluxLifted p (u s) y *
          deriv (fun z : ℝ =>
            intervalFullSemigroupOperator (t - s) φ z) y
        ∂ intervalMeasure 1| ≤ G s
/-- Standard semigroup/Duhamel facts sufficient to discharge the
negative-part semigroup-weak field after the restricted lagwise B_N dualities
have been supplied. -/
structure NegativePartStandardHeatSemigroupDuhamelFacts
    (p : CM2Params) (T : ℝ) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop where
  gradient_tminus_half :
    NeumannHeatGradientTMinusHalfBound
  source_endpoint_l2_lebesgue :
    ∀ t, 0 < t → t ≤ T →
      HeatDuhamelEndpointLebesguePointFact
        (fun s => truncatedLogisticLifted p (u s))
        (negativePartTest u t) t
  chem_endpoint_l2_lebesgue :
    ∀ t, 0 < t → t ≤ T →
      ChemotaxisDuhamelEndpointLebesguePointFact p u
        (negativePartTest u t) t
  source_dct_dominator :
    ∀ t, 0 < t → t ≤ T →
      HeatDuhamelDCTDominatingFunction
        (fun s => truncatedLogisticLifted p (u s))
        (negativePartTest u t) t
  chem_dct_dominator :
    ∀ t, 0 < t → t ≤ T →
      ChemotaxisDuhamelDCTDominatingFunction p u
        (negativePartTest u t) t
  semigroup_form_identity :
    ∀ t, 0 < t → t ≤ T →
      negativePartTestedLegWeakContribution
          (negativePartInitialHeatLeg u₀) t (negativePartTest u t)
        = 0
  source_duhamel_differentiation :
    ∀ t, 0 < t → t ≤ T →
      negativePartTestedLegWeakContribution
          (negativePartLogisticDuhamelLeg p u) t (negativePartTest u t)
        = negativePartLogisticWeakTerm p u t
  hminusone_duhamel_differentiation_after_restricted_duality :
    ∀ t, 0 < t → t ≤ T →
      (∀ s, 0 < s → s < t →
        TruncatedBNDualityForTestAt p u t s (negativePartTest u t)) →
      negativePartTestedLegWeakContribution
          (negativePartChemotaxisDuhamelLeg p u) t (negativePartTest u t)
        = -negativePartChemWeakTerm p u t
  tested_mild_decomposition :
    TruncatedConjugateMildSolution p T u₀ u →
      ∀ t, 0 < t → t ≤ T →
        negativePartTestedWeakLHS u t
          =
        negativePartTestedLegWeakContribution
            (negativePartInitialHeatLeg u₀) t (negativePartTest u t)
          + (-p.χ₀) *
            negativePartTestedLegWeakContribution
              (negativePartChemotaxisDuhamelLeg p u) t
              (negativePartTest u t)
          + negativePartTestedLegWeakContribution
              (negativePartLogisticDuhamelLeg p u) t
              (negativePartTest u t)
/-- Constructor for the cron2 negative-part semigroup-weak atom from standard
Neumann semigroup/Duhamel facts and the already-proved restricted lagwise B_N
duality. -/
theorem negativePartMildSemigroupWeakAfterFluxTestDuality_of_standardHeatSemigroupDuhamelFacts
    {p : CM2Params} {T : ℝ} {u₀ : intervalDomainPoint → ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (H : NegativePartStandardHeatSemigroupDuhamelFacts p T u₀ u) :
    NegativePartMildSemigroupWeakAfterFluxTestDuality p T u₀ u := by
  intro hmild t ht htT hdual
  change
    negativePartTestedWeakLHS u t
      =
    p.χ₀ * negativePartChemWeakTerm p u t
      + negativePartLogisticWeakTerm p u t
  rw [H.tested_mild_decomposition hmild t ht htT,
    H.semigroup_form_identity t ht htT,
    H.hminusone_duhamel_differentiation_after_restricted_duality
      t ht htT hdual,
    H.source_duhamel_differentiation t ht htT]
  ring
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


