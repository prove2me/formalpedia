-- Prove2me | Definitions.hex_75.hex_ff.Def_Chemotaxis_Paper2_IntervalConjugateKernelIBP
-- name    : Chemotaxis_Paper2_IntervalConjugateKernelIBP
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:22.6979+00:00
-- url     : https://prove2.me/theorems/75ffcd2b-9869-5bbe-9702-f0130e1d6d3f
-- title:
--   Integration by Parts for the Neumann Conjugate Kernel
-- statement:
--   The regularity condition for a real flux $Q$ requires continuity on $[0,1]$, differentiability at every point of $(0,1)$ outside some countable set, and integrability of $Q'$ over $[0,1]$. An auxiliary identity equates integration against Lebesgue measure restricted to $[0,1]$ with the interval integral from $0$ to $1$. For $t>0$ and $x\in\mathbb R$, if $Q(0)=Q(1)=0$, then
--   $$
--   (B_tQ)(x)=(S_tQ')(x).
--   $$
--   Here $B_t$ is the conjugate Neumann kernel operator and $S_t$ is the Neumann heat semigroup. The identity is stated for fluxes differentiable throughout the interior, for fluxes differentiable off a specified countable set, and under the bundled regularity condition.
--
--   The identity transfers the spatial derivative from the kernel to the flux without a boundary term. The countable exceptional set permits corners such as those at transversal zeros of a positive-part flux.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateKernelIBP.lean, lines 30-169, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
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
open MeasureTheory intervalIntegral Set
open scoped NNReal Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalConjugateKernelIBP
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalMeasure intervalSet)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator
  continuousOn_intervalNeumannFullKernel_snd hasDerivAt_intervalNeumannFullKernel_snd
  intervalIntegrable_deriv_intervalNeumannFullKernel_snd)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
/-- Regularity predicate for one-dimensional integration by parts with a
countable exceptional set.  Positive-part fluxes naturally satisfy this shape:
their only possible corners are transversal zeros. -/
def IntervalIBPRegularity (Q : ℝ → ℝ) : Prop :=
  ∃ exceptional : Set ℝ,
    exceptional.Countable ∧
    ContinuousOn Q (Icc (0 : ℝ) 1) ∧
    (∀ y ∈ Ioo (0 : ℝ) 1 \ exceptional,
      HasDerivAt Q (deriv Q y) y) ∧
    IntervalIntegrable (deriv Q) volume 0 1
lemma intervalMeasure_one_integral_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ y, f y ∂ intervalMeasure 1) = ∫ y in (0 : ℝ)..1, f y := by
  unfold intervalMeasure intervalSet
  change (∫ y in Icc (0 : ℝ) 1, f y ∂ volume) = ∫ y in (0 : ℝ)..1, f y
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
theorem intervalConjugateKernelOperator_eq_semigroup_deriv
    {t x : ℝ} (ht : 0 < t) {Q : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (uIcc (0 : ℝ) 1))
    (hQ_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (deriv Q y) y)
    (hQ_deriv_int :
      IntervalIntegrable (fun y : ℝ => deriv Q y) volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0) :
    intervalConjugateKernelOperator t Q x =
      intervalFullSemigroupOperator t (deriv Q) x := by
  classical
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  set K : ℝ → ℝ := fun y : ℝ => intervalNeumannFullKernel t x y with hK
  set K' : ℝ → ℝ :=
    fun y : ℝ => deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y with hK'
  have hK_cont : ContinuousOn K (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le h01]
    simpa [K] using continuousOn_intervalNeumannFullKernel_snd ht x
  have hK_deriv :
      ∀ y ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt K (K' y) y := by
    intro y _hy
    have h := hasDerivAt_intervalNeumannFullKernel_snd ht x y
    simpa [K, K', h.deriv] using h
  have hQ_deriv_minmax :
      ∀ y ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt Q (deriv Q y) y := by
    intro y hy
    have hy' : y ∈ Ioo (0 : ℝ) 1 := by
      simpa [min_eq_left h01, max_eq_right h01] using hy
    exact hQ_deriv y hy'
  have hK'_int : IntervalIntegrable K' volume 0 1 := by
    simpa [K'] using intervalIntegrable_deriv_intervalNeumannFullKernel_snd ht x
  have hIBP :
      (∫ y in (0 : ℝ)..1, K y * deriv Q y) =
        K 1 * Q 1 - K 0 * Q 0 - ∫ y in (0 : ℝ)..1, K' y * Q y :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hK_cont hQ_cont hK_deriv hQ_deriv_minmax hK'_int hQ_deriv_int
  have hIBP_zero :
      (∫ y in (0 : ℝ)..1, K y * deriv Q y) =
        - ∫ y in (0 : ℝ)..1, K' y * Q y := by
    simpa [hQ0, hQ1] using hIBP
  unfold intervalConjugateKernelOperator intervalFullSemigroupOperator
  rw [intervalMeasure_one_integral_eq_intervalIntegral
    (f := fun y : ℝ =>
      deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * Q y)]
  rw [intervalMeasure_one_integral_eq_intervalIntegral
    (f := fun y : ℝ => intervalNeumannFullKernel t x y * deriv Q y)]
  simpa [K, K'] using hIBP_zero.symm
/-- Operator-level integration by parts when the flux is differentiable away
from a countable exceptional set.  This is the form needed for a positive-part
flux: transversal zeros may create corners, but they form a countable set. -/
theorem intervalConjugateKernelOperator_eq_semigroup_deriv_off_countable
    {t x : ℝ} (ht : 0 < t) {Q : ℝ → ℝ} {s : Set ℝ}
    (hs : s.Countable)
    (hQ_cont : ContinuousOn Q (Icc (0 : ℝ) 1))
    (hQ_deriv : ∀ y ∈ Ioo (0 : ℝ) 1 \ s,
      HasDerivAt Q (deriv Q y) y)
    (hQ_deriv_int : IntervalIntegrable (deriv Q) volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0) :
    intervalConjugateKernelOperator t Q x =
      intervalFullSemigroupOperator t (deriv Q) x := by
  classical
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  set K : ℝ → ℝ := fun y : ℝ => intervalNeumannFullKernel t x y with hK
  set K' : ℝ → ℝ :=
    fun y : ℝ => deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y with hK'
  have hK_cont : ContinuousOn K (Icc (0 : ℝ) 1) := by
    simpa [K] using continuousOn_intervalNeumannFullKernel_snd ht x
  have hK_deriv : ∀ y : ℝ, HasDerivAt K (K' y) y := by
    intro y
    simpa [K, K', (hasDerivAt_intervalNeumannFullKernel_snd ht x y).deriv] using
      hasDerivAt_intervalNeumannFullKernel_snd ht x y
  have hK'_int : IntervalIntegrable K' volume 0 1 := by
    simpa [K'] using intervalIntegrable_deriv_intervalNeumannFullKernel_snd ht x
  have hprod_cont : ContinuousOn (fun y => K y * Q y) (Icc (0 : ℝ) 1) :=
    hK_cont.mul hQ_cont
  have hprod_deriv : ∀ y ∈ Ioo (0 : ℝ) 1 \ s,
      HasDerivAt (fun z => K z * Q z) (K' y * Q y + K y * deriv Q y) y := by
    intro y hy
    exact (hK_deriv y).mul (hQ_deriv y hy)
  have hQ_cont_u : ContinuousOn Q (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le h01] using hQ_cont
  have hK_cont_u : ContinuousOn K (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le h01] using hK_cont
  have hleft_int : IntervalIntegrable (fun y => K' y * Q y) volume 0 1 :=
    hK'_int.mul_continuousOn hQ_cont_u
  have hright_int : IntervalIntegrable (fun y => K y * deriv Q y) volume 0 1 :=
    hQ_deriv_int.continuousOn_mul hK_cont_u
  have hFTC :
      (∫ y in (0 : ℝ)..1, K' y * Q y + K y * deriv Q y) =
        K 1 * Q 1 - K 0 * Q 0 :=
    MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun y => K y * Q y)
      (fun y => K' y * Q y + K y * deriv Q y)
      h01 hs hprod_cont hprod_deriv (hleft_int.add hright_int)
  have hsum_zero :
      (∫ y in (0 : ℝ)..1, K' y * Q y) +
          (∫ y in (0 : ℝ)..1, K y * deriv Q y) = 0 := by
    rw [← intervalIntegral.integral_add hleft_int hright_int]
    simpa [hQ0, hQ1] using hFTC
  have hIBP_zero :
      (∫ y in (0 : ℝ)..1, K y * deriv Q y) =
        -∫ y in (0 : ℝ)..1, K' y * Q y := by
    linarith
  unfold intervalConjugateKernelOperator intervalFullSemigroupOperator
  rw [intervalMeasure_one_integral_eq_intervalIntegral
    (f := fun y : ℝ =>
      deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * Q y)]
  rw [intervalMeasure_one_integral_eq_intervalIntegral
    (f := fun y : ℝ => intervalNeumannFullKernel t x y * deriv Q y)]
  simpa [K, K'] using hIBP_zero.symm
theorem intervalConjugateKernelOperator_eq_semigroup_deriv_of_regularity
    {t x : ℝ} (ht : 0 < t) {Q : ℝ → ℝ}
    (H : IntervalIBPRegularity Q)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0) :
    intervalConjugateKernelOperator t Q x =
      intervalFullSemigroupOperator t (deriv Q) x :=
  by
    rcases H with ⟨exceptional, hexceptional, hcont, hderiv, hint⟩
    exact intervalConjugateKernelOperator_eq_semigroup_deriv_off_countable
      ht hexceptional hcont hderiv hint hQ0 hQ1
end Chemotaxis.Paper2.IntervalConjugateKernelIBP
end
end


