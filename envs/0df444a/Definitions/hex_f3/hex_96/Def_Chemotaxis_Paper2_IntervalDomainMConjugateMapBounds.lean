-- Prove2me | Definitions.hex_f3.hex_96.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds
-- name    : Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:11:10.822133+00:00
-- url     : https://prove2.me/theorems/f39645ab-10e3-5d9f-a90c-03afc41b68a8
-- title:
--   Flux constants on a positive strip and time integrability
-- statement:
--   On the strip $0<c\le w\le M$, the bundle defines a uniform flux size constant and a flux Lipschitz constant. If $\omega_k$ are the Neumann resolver gradient weights, the size constant is
--   $$
--   C_Q(M)=M^m\left(\sum_{k=0}^{\infty}\omega_k^2\right)^{1/2}\bigl(2\nu M^\gamma\bigr).
--   $$
--   The Lipschitz constant uses the Lipschitz constants of the power functions with exponents $m$ and $\gamma$ on $[c,M]$. Its full expression is not included in the excerpt. A separate auxiliary result gives time integrability of the conjugate-kernel flux contribution over the active integration window. The visible hypotheses include $0<c\le M$ and a nonnegative kernel bound constant, but the remaining hypotheses are not shown.
--
--   The constants quantify the size and variation of the nonlinear flux, while the integrability result provides the time integral used in the mild formulation.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMapBounds.lean, lines 38-155, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_34.hex_55.Def_Chemotaxis_Paper2_IntervalConjugateChemFluxIntegrable
import Definitions.hex_29.hex_d0.Def_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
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
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator conjugateDuhamel_sup_bound conjugateDuhamel_diff_sup_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform size of the faithful general-`m` flux on `0 < c ≤ u ≤ M`. -/
def chemFluxMSupConstant (p : CM2Params) (M : ℝ) : ℝ :=
  M ^ p.m *
    (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2) *
      (2 * (p.ν * M ^ p.γ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Lipschitz constant of the faithful general-`m` flux on `c ≤ u ≤ M`. -/
def chemFluxMLipschitzConstant (p : CM2Params) (c M : ℝ) : ℝ :=
  powerLip p.m c M *
      (Real.sqrt (∑' k : ℕ,
        (intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * M ^ p.γ))) +
    M ^ p.m *
      (Real.sqrt (∑' k : ℕ,
        (intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * powerLip p.γ c M))) +
    M ^ p.m *
      (Real.sqrt (∑' k : ℕ,
        (intervalNeumannResolverGradWeight p k) ^ 2) *
          (2 * (p.ν * M ^ p.γ))) * p.β *
      (Real.sqrt (∑' k : ℕ,
        (intervalNeumannResolverWeight p k) ^ 2) *
          (2 * (p.ν * powerLip p.γ c M)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound) in
/-- The faithful general-`m` B-form leg is time-integrable on the active
window.  The zero extension is used only to feed the global measurable-bound
theorem; on `(0,t]` it agrees with the actual flux. -/
theorem chemFluxMLifted_duhamel_intervalIntegrable_of_positive_cone
    (p : CM2Params) {T M c CQ : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hCQ : 0 ≤ CQ)
    {w : ℝ → intervalDomainPoint → ℝ}
    (hbound : ∀ s, 0 < s → s ≤ T → ∀ x, |w s x| ≤ M)
    (hfloor : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ w s x)
    (hcont : HasContinuousSlices T w) (hmeas : HasJointMeasurability w)
    (hQbound : ∀ s, 0 < s → s ≤ T → ∀ y,
      |chemFluxMLifted p (w s) y| ≤ CQ)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    IntervalIntegrable
      (fun s => intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (w s)) x.1) volume 0 t := by
  let q : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ T then chemFluxMLifted p (w s) y else 0
  have hq_meas : Measurable (fun z : ℝ × ℝ => q z.1 z.2) := by
    have hbase := chemFluxMLifted_uncurry_measurable (p := p) (u := w) hmeas
    exact Measurable.ite
      (((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
        ((isClosed_Iic.preimage continuous_fst).measurableSet))
      hbase measurable_const
  have hq_int : ∀ s, Integrable (q s) (intervalMeasure 1) := by
    intro s
    simp only [q]
    split_ifs with hs
    · exact chemFluxMLifted_integrable_of_pos_slice p hc hcM
        (hbound s hs.1 hs.2) (hfloor s hs.1 hs.2) (hcont s hs.1 hs.2)
    · exact integrable_zero ℝ ℝ (intervalMeasure 1)
  have hq_sup : ∀ s y, |q s y| ≤ CQ := by
    intro s y
    simp only [q]
    split_ifs with hs
    · exact hQbound s hs.1 hs.2 y
    · simpa using hCQ
  have hcut :=
    conjugateDuhamel_intervalIntegrable_of_measurable_bound
      ht hCQ hq_meas hq_int hq_sup (x := x.1)
  have heq : Set.EqOn
      (fun s => intervalConjugateKernelOperator (t - s) (q s) x.1)
      (fun s => intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (w s)) x.1) (Set.uIoc 0 t) := by
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hqs : q s = chemFluxMLifted p (w s) := by
      funext y
      simp only [q, if_pos (And.intro hs.1 (hs.2.trans htT))]
    change intervalConjugateKernelOperator (t - s) (q s) x.1 =
      intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (w s)) x.1
    rw [hqs]
  exact hcut.congr heq
end Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
end
end


