-- Prove2me | Definitions.hex_25.hex_cf.Def_Chemotaxis_Paper2_IntervalConjugateSemigroupComposition
-- name    : Chemotaxis_Paper2_IntervalConjugateSemigroupComposition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:06:13.632913+00:00
-- url     : https://prove2.me/theorems/25cf43e6-ca71-5db2-88ee-27e2262f04bc
-- title:
--   Composition and spatial gradient estimates for the conjugate kernel
-- statement:
--   For a continuous flux source $Q$ and a positive lag $r$, each cosine coefficient of the conjugate kernel output is the sine coefficient of $Q$ in the corresponding normalization multiplied by $n\pi e^{-r(n\pi)^2}$ for $n\ge0$. For each such $r$ the output coefficients are bounded uniformly in the mode index. If $Q$ is also integrable on $[0,1]$ and uniformly bounded at every spatial argument, the Neumann heat operator $S$ and the conjugate kernel operator $A$ satisfy
--   $$
--   (S(a)A(b)Q)(x)=(A(a+b)Q)(x),\qquad a>0,\quad b>0,\quad x\in[0,1].
--   $$
--   Splitting a positive lag into two equal parts identifies the interior derivative with the gradient of the corresponding Neumann heat profile and gives a spatial Hölder estimate of order $0<\eta<1$. A separate estimate of the same Hölder order treats the differentiated flux as the heat source under the flux integration by parts hypotheses, including interior differentiability and an integrable, bounded flux derivative.
--
--   These results give two ways to estimate the spatial gradient of a conjugate kernel output, one using the flux itself and the other using its derivative under the stated flux hypotheses.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateSemigroupComposition.lean, lines 36-213, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6a.hex_61.Def_Chemotaxis_Paper2_IntervalConjugateKernelHolder
import Definitions.hex_75.hex_ff.Def_Chemotaxis_Paper2_IntervalConjugateKernelIBP
import Definitions.hex_a6.hex_af.Def_Chemotaxis_Paper2_IntervalConjugateSourceTransferIdentities
import Definitions.hex_b2.hex_d8.Def_Chemotaxis_Paper2_IntervalPicardIterateRestart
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
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
open MeasureTheory Filter
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugateCosineSeries (intervalConjugateKernelOperator_cosineSeries intervalSineInner)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalPicardIterateRestart (cosineCoeffs_of_l1_cosineSeries)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Cosine coefficients of a positive-time conjugate-kernel output, in the
normalisation used by its explicit cosine series. -/
theorem intervalConjugateKernelOperator_cosineCoeff_native
    {t : ℝ} (ht : 0 < t) {Q : ℝ → ℝ} (hQ : Continuous Q) (n : ℕ) :
    cosineCoeffs (fun x => intervalConjugateKernelOperator t Q x) n =
      Real.exp (-t * unitIntervalCosineEigenvalue n) *
        (((n : ℝ) * Real.pi) * intervalSineInner Q n) := by
  have hseries :
      (fun x => intervalConjugateKernelOperator t Q x) =
        fun x => ∑' k : ℕ,
          (Real.exp (-t * unitIntervalCosineEigenvalue k) *
            (((k : ℝ) * Real.pi) * intervalSineInner Q k)) * cosineMode k x :=
    funext fun x => intervalConjugateKernelOperator_cosineSeries ht hQ x
  rw [hseries]
  exact cosineCoeffs_of_l1_cosineSeries
    (Chemotaxis.Paper2.IntervalConjugateSourceTransfer.conjugateKernel_coeff_summable
      ht hQ) n
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The conjugate-kernel output has uniformly bounded cosine coefficients at
every positive time. -/
theorem intervalConjugateKernelOperator_cosineCoeff_bounded
    {t : ℝ} (ht : 0 < t) {Q : ℝ → ℝ} (hQ : Continuous Q) :
    ∃ M : ℝ, ∀ n,
      |cosineCoeffs (fun x => intervalConjugateKernelOperator t Q x) n| ≤ M := by
  let c : ℕ → ℝ := fun n =>
    Real.exp (-t * unitIntervalCosineEigenvalue n) *
      (((n : ℝ) * Real.pi) * intervalSineInner Q n)
  have hsum : Summable (fun n => |c n|) := by
    simpa [c] using
      Chemotaxis.Paper2.IntervalConjugateSourceTransfer.conjugateKernel_coeff_summable
        ht hQ
  refine ⟨∑' n, |c n|, fun n => ?_⟩
  rw [intervalConjugateKernelOperator_cosineCoeff_native ht hQ n]
  exact hsum.le_tsum n (fun j _ => abs_nonneg (c j))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A positive Neumann heat step after a positive conjugate-kernel step is the
single conjugate-kernel step at the sum of the two times. -/
theorem intervalFullSemigroupOperator_comp_conjugateKernel
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalFullSemigroupOperator a
        (fun y => intervalConjugateKernelOperator b Q y) x =
      intervalConjugateKernelOperator (a + b) Q x := by
  have hBcont : Continuous
      (fun y => intervalConjugateKernelOperator b Q y) := by
    have hBdiff : Differentiable ℝ
        (fun y => intervalConjugateKernelOperator b Q y) := fun y =>
      (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
        hb hQint hQbound y).differentiableAt
    exact hBdiff.continuous
  obtain ⟨M, hM⟩ :=
    intervalConjugateKernelOperator_cosineCoeff_bounded hb hQcont
  rw [Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
    ha hBcont hM hx]
  rw [Chemotaxis.IntervalConjugateCosineSeries.intervalConjugateKernelOperator_cosineSeries
    (by linarith : 0 < a + b) hQcont x]
  unfold unitIntervalCosineHeatValue unitIntervalCosineHeatPointWeight
  apply tsum_congr
  intro n
  rw [intervalConjugateKernelOperator_cosineCoeff_native hb hQcont n]
  simp only [unitIntervalCosineMode, cosineMode]
  rw [show
      Real.exp (-a * unitIntervalCosineEigenvalue n) *
          Real.cos ((n : ℝ) * Real.pi * x) *
            (Real.exp (-b * unitIntervalCosineEigenvalue n) *
              ((n : ℝ) * Real.pi * intervalSineInner Q n)) =
        (Real.exp (-a * unitIntervalCosineEigenvalue n) *
          Real.exp (-b * unitIntervalCosineEigenvalue n)) *
            ((n : ℝ) * Real.pi * intervalSineInner Q n) *
              Real.cos ((n : ℝ) * Real.pi * x) by ring]
  rw [← Real.exp_add]
  congr 1
  ring_nf
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Positive-time factorisation converts the spatial derivative of a
conjugate-kernel output into a standard heat-semigroup gradient. -/
theorem intervalConjugateKernelOperator_deriv_eq_splitSemigroup
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z => intervalConjugateKernelOperator r Q z) x =
      deriv (fun z => intervalFullSemigroupOperator (r / 2)
        (fun y => intervalConjugateKernelOperator (r / 2) Q y) z) x := by
  have hr2 : 0 < r / 2 := by positivity
  have hev :
      (fun z => intervalFullSemigroupOperator (r / 2)
        (fun y => intervalConjugateKernelOperator (r / 2) Q y) z)
        =ᶠ[nhds x]
      (fun z => intervalConjugateKernelOperator r Q z) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    have hcomp := intervalFullSemigroupOperator_comp_conjugateKernel
      hr2 hr2 hQcont hQint hQbound (Set.Ioo_subset_Icc_self hz)
    simpa [show r / 2 + r / 2 = r by ring] using hcomp
  exact hev.deriv_eq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- For bounded data, a positive conjugate-kernel slice has a Holder spatial
derivative after splitting its elapsed time into two heat steps. -/
theorem intervalConjugateKernelOperator_deriv_holder_of_split
    {r eta : ℝ} (hr : 0 < r) (heta0 : 0 < eta) (heta1 : eta < 1)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun z => intervalConjugateKernelOperator r Q z) x -
        deriv (fun z => intervalConjugateKernelOperator r Q z) y| ≤
      (2 : ℝ) ^ (1 - eta) *
          (secondDerivSmoothingConst ^ eta *
            gradSmoothingConst ^ (1 - eta)) *
        (r / 2) ^ (-((1 + eta) / 2) : ℝ) *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (r / 2) ^ (-(1 / 2) : ℝ) * CQ) * |x - y| ^ eta := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  have hBdiff : Differentiable ℝ B := fun z =>
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hr2 hQint hQbound z).differentiableAt
  have hBmeas : AEStronglyMeasurable B (intervalMeasure 1) :=
    hBdiff.continuous.aestronglyMeasurable
  have hBbound : ∀ z,
      |B z| ≤
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (r / 2) ^ (-(1 / 2) : ℝ) * CQ := by
    intro z
    exact Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_abs_le
      hr2 hQint hQbound z
  have hsmooth := neumannHeatGradient_Linf_to_Ctheta
    hr2 heta0 heta1 hBmeas hBbound x y
  rw [intervalConjugateKernelOperator_deriv_eq_splitSemigroup
      hr hQcont hQint hQbound hx,
    intervalConjugateKernelOperator_deriv_eq_splitSemigroup
      hr hQcont hQint hQbound hy]
  simpa [B] using hsmooth
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- After the flux integration-by-parts identity, a bounded weak derivative is
smoothed by the ordinary Neumann heat gradient. -/
theorem intervalConjugateKernelOperator_deriv_holder_of_deriv
    {r eta : ℝ} (hr : 0 < r) (heta0 : 0 < eta) (heta1 : eta < 1)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Q (deriv Q z) z)
    (hQderiv_int : IntervalIntegrable (deriv Q) volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    {CQd : ℝ} (hQderiv_bound : ∀ z, |deriv Q z| ≤ CQd)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun z => intervalConjugateKernelOperator r Q z) x -
        deriv (fun z => intervalConjugateKernelOperator r Q z) y| ≤
      (2 : ℝ) ^ (1 - eta) *
          (secondDerivSmoothingConst ^ eta *
            gradSmoothingConst ^ (1 - eta)) *
        r ^ (-((1 + eta) / 2) : ℝ) * CQd * |x - y| ^ eta := by
  have _ := hx
  have _ := hy
  have hIBP : ∀ z,
      intervalConjugateKernelOperator r Q z =
        intervalFullSemigroupOperator r (deriv Q) z := fun z =>
    Chemotaxis.Paper2.IntervalConjugateKernelIBP.intervalConjugateKernelOperator_eq_semigroup_deriv
      hr hQcont.continuousOn hQderiv hQderiv_int hQ0 hQ1
  have heqx :
      (fun z => intervalConjugateKernelOperator r Q z) =ᶠ[nhds x]
        (fun z => intervalFullSemigroupOperator r (deriv Q) z) :=
    Filter.Eventually.of_forall hIBP
  have heqy :
      (fun z => intervalConjugateKernelOperator r Q z) =ᶠ[nhds y]
        (fun z => intervalFullSemigroupOperator r (deriv Q) z) :=
    Filter.Eventually.of_forall hIBP
  have hQderiv_meas := hQderiv_int.aestronglyMeasurable
  rw [Chemotaxis.HeatKernelGradientEstimates.unitIntervalIocMeasure_eq_intervalMeasure]
    at hQderiv_meas
  have hsmooth := neumannHeatGradient_Linf_to_Ctheta
    hr heta0 heta1 hQderiv_meas hQderiv_bound x y
  rw [heqx.deriv_eq, heqy.deriv_eq]
  simpa using hsmooth
end Chemotaxis.Paper2
end
end


