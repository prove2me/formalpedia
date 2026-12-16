-- Prove2me | Definitions.hex_b5.hex_c5.Def_Chemotaxis_Paper2_IntervalBFormRegularFluxDuality
-- name    : Chemotaxis_Paper2_IntervalBFormRegularFluxDuality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:51.948486+00:00
-- url     : https://prove2.me/theorems/b5c51173-d0a9-5c57-847d-125edfc016d5
-- title:
--   Regular Neumann kernel duality for an integrable flux and test
-- statement:
--   With $G_\tau$ the real-line heat kernel and $K_\tau$ the full Neumann heat kernel on the unit interval, the bundle introduces the reflected derivative series
--   $$
--   \sum_{k\in\mathbb Z}G_\tau'(x-y+2k)+\sum_{k\in\mathbb Z}G_\tau'(x+y+2k).
--   $$
--   The series is jointly measurable in $(\tau,x,y)$ and equals $\partial_xK_\tau(x,y)$ for every $x,y\in\mathbb R$ when $\tau>0$. The product interval measure is concentrated on $[0,1]^2$. For every $\tau>0$ and $g,\psi\in L^1([0,1])$, the function $\partial_yK_\tau(x,y)g(y)\psi(x)$ is integrable for this product measure.
--
--   The bundle also introduces bounded measurable data for real functions on the real line, requiring almost-everywhere strong measurability with respect to the interval measure and a uniform absolute bound at every real argument. Such functions are integrable for the interval measure. When these data hold for the truncated flux at time $s$ and for the chosen test, the fixed-lag Neumann duality holds if $s<t$.
--
--   The auxiliary kernel facts provide the product integrability needed for the exchange of spatial integrals. The bounded measurable data supply this duality for the specified flux slice and test at a positive lag.
-- source:
--   Chemotaxis/Paper2/IntervalBFormRegularFluxDuality.lean, lines 21-233, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_cf.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSDependentMeasurable
import Definitions.hex_f6.hex_57.Def_Chemotaxis_Paper2_IntervalBFormBNDuality
import Definitions.hex_53.hex_32.Def_Chemotaxis_Paper2_IntervalBFormMildToWeak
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
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalMeasure intervalSet intervalMeasure_integrable_of_abs_bound)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
noncomputable section
namespace Chemotaxis.IntervalNeumannFullKernel
/-- First-variable derivative series for the full Neumann kernel, used only for
regular Fubini integrability of the concrete flux/test pair. -/
def regularFluxKernelDerivSeries (τ x y : ℝ) : ℝ :=
  (∑' k : ℤ, deriv (fun z : ℝ => heatKernel τ z) (x - y + 2 * (k : ℝ))) +
    (∑' k : ℤ, deriv (fun z : ℝ => heatKernel τ z) (x + y + 2 * (k : ℝ)))
theorem regularFluxKernelDerivSeries_joint_measurable :
    Measurable (fun q : (ℝ × ℝ) × ℝ =>
      regularFluxKernelDerivSeries q.1.1 q.1.2 q.2) := by
  set g₁ : ℤ → (ℝ × ℝ) × ℝ → ℝ :=
    fun k q => deriv (fun z : ℝ => heatKernel q.1.1 z)
      (q.1.2 - q.2 + 2 * (k : ℝ)) with hg₁_def
  set g₂ : ℤ → (ℝ × ℝ) × ℝ → ℝ :=
    fun k q => deriv (fun z : ℝ => heatKernel q.1.1 z)
      (q.1.2 + q.2 + 2 * (k : ℝ)) with hg₂_def
  have hg₁_meas : ∀ k, Measurable (g₁ k) := by
    intro k
    have heq : g₁ k =
        fun q : (ℝ × ℝ) × ℝ =>
          -((q.1.2 - q.2 + 2 * (k : ℝ)) / (2 * q.1.1)) *
            heatKernel q.1.1 (q.1.2 - q.2 + 2 * (k : ℝ)) := by
      funext q
      simp only [hg₁_def]
      exact deriv_heatKernel_global q.1.1 (q.1.2 - q.2 + 2 * (k : ℝ))
    rw [heq]
    unfold heatKernel
    fun_prop
  have hg₂_meas : ∀ k, Measurable (g₂ k) := by
    intro k
    have heq : g₂ k =
        fun q : (ℝ × ℝ) × ℝ =>
          -((q.1.2 + q.2 + 2 * (k : ℝ)) / (2 * q.1.1)) *
            heatKernel q.1.1 (q.1.2 + q.2 + 2 * (k : ℝ)) := by
      funext q
      simp only [hg₂_def]
      exact deriv_heatKernel_global q.1.1 (q.1.2 + q.2 + 2 * (k : ℝ))
    rw [heq]
    unfold heatKernel
    fun_prop
  have hsum_aux : ∀ (z : ℝ) (q : (ℝ × ℝ) × ℝ),
      Summable (fun k : ℤ => deriv (fun u : ℝ => heatKernel q.1.1 u)
        (z + 2 * (k : ℝ))) := by
    intro z q
    rcases lt_or_ge 0 q.1.1 with hτ | hτ
    · exact latticeGaussianGradSummable hτ z
    · have hz : (fun k : ℤ => deriv (fun u : ℝ => heatKernel q.1.1 u)
          (z + 2 * (k : ℝ))) = fun _ : ℤ => (0 : ℝ) := by
        funext k
        have hzero : (fun u : ℝ => heatKernel q.1.1 u) = fun _ : ℝ => (0 : ℝ) := by
          funext u
          exact heatKernel_of_nonpos hτ u
        rw [hzero, deriv_const]
      rw [hz]
      exact summable_zero
  have hg₁_sum : ∀ q, Summable (fun k : ℤ => g₁ k q) :=
    fun q => hsum_aux (q.1.2 - q.2) q
  have hg₂_sum : ∀ q, Summable (fun k : ℤ => g₂ k q) :=
    fun q => hsum_aux (q.1.2 + q.2) q
  have hmeas := (measurable_tsum_int_of_summable hg₁_meas hg₁_sum).add
    (measurable_tsum_int_of_summable hg₂_meas hg₂_sum)
  have hsimpa := hmeas
  simp only [regularFluxKernelDerivSeries, g₁, g₂] at hsimpa ⊢; exact hsimpa
theorem regularFluxKernelDerivSeries_eq_deriv_fst
    {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    regularFluxKernelDerivSeries τ x y =
      deriv (fun z : ℝ => intervalNeumannFullKernel τ z y) x := by
  simp [regularFluxKernelDerivSeries,
    (hasDerivAt_intervalNeumannFullKernel_fst hτ x y).deriv]
end Chemotaxis.IntervalNeumannFullKernel
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalMeasure intervalSet intervalMeasure_integrable_of_abs_bound)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
 lemma intervalMeasure_prod_mem_unit :
    ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure 1).prod (intervalMeasure 1)),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : ∀ᵐ x : ℝ ∂(intervalMeasure 1), x ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [intervalMeasure, intervalSet]
    exact ae_restrict_mem measurableSet_Icc
  have hy : ∀ᵐ y : ℝ ∂(intervalMeasure 1), y ∈ Set.Icc (0 : ℝ) 1 := hx
  rw [MeasureTheory.Measure.ae_prod_iff_ae_ae]
  · filter_upwards [hx] with x hxmem
    filter_upwards [hy] with y hymem
    exact ⟨hxmem, hymem⟩
  · exact measurableSet_Icc.prod measurableSet_Icc
/-- A bounded measurable real function on `[0,1]`, represented against the
project's concrete interval measure. -/
structure BoundedMeasurableInterval (f : ℝ → ℝ) where
  measurable : AEStronglyMeasurable f (intervalMeasure 1)
  boundConstant : ℝ
  bound : ∀ x, |f x| ≤ boundConstant
theorem BoundedMeasurableInterval.integrable
    {f : ℝ → ℝ} (H : BoundedMeasurableInterval f) :
    Integrable f (intervalMeasure 1) :=
  intervalMeasure_integrable_of_abs_bound H.measurable H.bound
/-- Fubini integrability for the regular B_N identity, from L¹ flux and test
data on the finite interval. -/
theorem regularFlux_bN_fubini_integrable_of_integrable
    {τ : ℝ} (hτ : 0 < τ) {g ψ : ℝ → ℝ}
    (hg : Integrable g (intervalMeasure 1))
    (hψ : Integrable ψ (intervalMeasure 1)) :
    Integrable
      (fun p : ℝ × ℝ =>
        deriv (fun y' : ℝ => intervalNeumannFullKernel τ p.1 y') p.2
          * g p.2 * ψ p.1)
      ((intervalMeasure 1).prod (intervalMeasure 1)) := by
  let μ := intervalMeasure 1
  set C : ℝ := ∑' k : ℤ,
    (heatGradWindowBound τ 0 2 k + heatGradWindowBound τ 0 2 k) with hC_def
  have hC_nonneg : 0 ≤ C := by
    rw [hC_def]
    exact tsum_nonneg fun k => by
      unfold heatGradWindowBound heatGradPointwiseBound
      positivity
  have hψg : Integrable (fun p : ℝ × ℝ => ψ p.1 * g p.2) (μ.prod μ) :=
    hψ.mul_prod hg
  have hmap : Measurable (fun p : ℝ × ℝ => ((τ, p.2), p.1)) := by
    exact (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  have hseries_meas :
      AEStronglyMeasurable
        (fun p : ℝ × ℝ => regularFluxKernelDerivSeries τ p.2 p.1)
        (μ.prod μ) :=
    (regularFluxKernelDerivSeries_joint_measurable.comp hmap).aestronglyMeasurable
  have hpre_meas :
      AEStronglyMeasurable
        (fun p : ℝ × ℝ =>
          regularFluxKernelDerivSeries τ p.2 p.1 * (ψ p.1 * g p.2))
        (μ.prod μ) :=
    hseries_meas.mul hψg.aestronglyMeasurable
  have hdom : Integrable (fun p : ℝ × ℝ => C * ‖ψ p.1 * g p.2‖) (μ.prod μ) :=
    hψg.norm.const_mul C
  have hpre_int : Integrable
      (fun p : ℝ × ℝ =>
        regularFluxKernelDerivSeries τ p.2 p.1 * (ψ p.1 * g p.2))
      (μ.prod μ) := by
    refine Integrable.mono' hdom hpre_meas ?_
    filter_upwards [intervalMeasure_prod_mem_unit] with p hp
    have hxabs : |p.2 - (0 : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hyabs : |p.1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hK :
        |regularFluxKernelDerivSeries τ p.2 p.1| ≤ C := by
      rw [regularFluxKernelDerivSeries_eq_deriv_fst hτ, hC_def]
      exact abs_deriv_intervalNeumannFullKernel_fst_le_const
        (t := τ) hτ (0 : ℝ) (z := p.2) (y := p.1) hxabs hyabs
    calc ‖regularFluxKernelDerivSeries τ p.2 p.1 * (ψ p.1 * g p.2)‖
        = |regularFluxKernelDerivSeries τ p.2 p.1| * ‖ψ p.1 * g p.2‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ C * ‖ψ p.1 * g p.2‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have htarget_eq :
      (fun p : ℝ × ℝ =>
        regularFluxKernelDerivSeries τ p.2 p.1 * (ψ p.1 * g p.2))
        =
      (fun p : ℝ × ℝ =>
        deriv (fun y' : ℝ => intervalNeumannFullKernel τ p.1 y') p.2
          * g p.2 * ψ p.1) := by
    funext p
    rw [regularFluxKernelDerivSeries_eq_deriv_fst hτ]
    rw [← deriv_intervalNeumannFullKernel_snd_eq_fst_swap hτ p.1 p.2]
    ring
  rwa [htarget_eq] at hpre_int
/-- Regular B_N data for exactly one chemotaxis flux slice and one test. -/
structure BNDualityForFluxTestAt
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (t s : ℝ) (φ : ℝ → ℝ) where
  flux_bounded :
    BoundedMeasurableInterval (truncatedChemFluxLifted p (u s))
  test_bounded :
    BoundedMeasurableInterval φ
/-- The bounded/measurable flux and test data give the concrete regular B_N
duality by applying `bN_duality_regular` to this pair only. -/
theorem BNDualityForFluxTestAt.duality
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    {t s : ℝ} {φ : ℝ → ℝ}
    (H : BNDualityForFluxTestAt p u t s φ) (hst : s < t) :
    TruncatedBNDualityForTestAt p u t s φ := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hflux_int :
      Integrable (truncatedChemFluxLifted p (u s)) (intervalMeasure 1) :=
    H.flux_bounded.integrable
  have htest_int : Integrable φ (intervalMeasure 1) :=
    H.test_bounded.integrable
  have hF_int :
      Integrable
        (fun q : ℝ × ℝ =>
          deriv
              (fun y' : ℝ =>
                intervalNeumannFullKernel (t - s) q.1 y') q.2
            * truncatedChemFluxLifted p (u s) q.2 * φ q.1)
        ((intervalMeasure 1).prod (intervalMeasure 1)) :=
    regularFlux_bN_fubini_integrable_of_integrable
      (τ := t - s) hτ hflux_int htest_int
  simpa [TruncatedBNDualityForTestAt] using
    (bN_duality_regular (τ := t - s) hτ
      (truncatedChemFluxLifted p (u s)) φ hF_int
      (fun y =>
        (intervalFullSemigroupOperator_hasDerivAt_fst
          hτ H.test_bounded.measurable H.test_bounded.bound y).deriv))
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


