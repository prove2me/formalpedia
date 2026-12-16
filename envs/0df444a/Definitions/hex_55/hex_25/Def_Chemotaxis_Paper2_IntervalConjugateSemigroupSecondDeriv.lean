-- Prove2me | Definitions.hex_55.hex_25.Def_Chemotaxis_Paper2_IntervalConjugateSemigroupSecondDeriv
-- name    : Chemotaxis_Paper2_IntervalConjugateSemigroupSecondDeriv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:20:10.7212+00:00
-- url     : https://prove2.me/theorems/5525010f-13b1-5ee1-840f-e7f7be576225
-- title:
--   Second spatial derivatives of conjugate kernel profiles
-- statement:
--   Equality of two real functions on $[0,1]$ gives local equality of their first derivative functions around every interior point. For a continuous flux $Q$ that is integrable on $[0,1]$ and uniformly bounded at every spatial argument, the Neumann reflection symmetries make the positive-lag factorization local around every point of $[0,1]$, including the endpoints
--   $$
--   A(r)Q=S(r/2)A(r/2)Q,\qquad r>0.
--   $$
--   This factorization gives a second spatial derivative and an explicit absolute Hessian bound on the closed interval without requiring a derivative of $Q$. In the differentiated-flux setting, $Q$ is continuous on $[0,1]$ and differentiable on $(0,1)$, and the flux integration by parts hypotheses apply. The second derivative is then represented by the Neumann heat Hessian applied to the flux derivative. Interior Hölder control of that derivative of order $0<\theta<1$ gives a cancellation estimate in the interior, and the same bound holds for the continuous Hessian representative at both endpoints.
--
--   The two estimates control the spatial Hessian of the conjugate contribution in complementary lag regimes. The half-step estimate uses only bounded flux data, while the cancellation estimate uses interior Hölder control of the flux derivative and does not require a separate endpoint Hölder hypothesis.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateSemigroupSecondDeriv.lean, lines 24-365, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_25.hex_cf.Def_Chemotaxis_Paper2_IntervalConjugateSemigroupComposition
import Definitions.hex_07.hex_54.Def_Chemotaxis_Paper2_IntervalFullKernelSecondDerivInteriorHolder
import Definitions.hex_01.hex_6d.Def_Chemotaxis_Paper2_IntervalFullSemigroupSecondDerivContinuous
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
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Equality on the closed physical interval implies local equality of the
first derivative functions at every interior point. -/
theorem deriv_eventuallyEq_of_eqOn_Icc
    {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (fun z => deriv f z) =ᶠ[nhds x] fun z => deriv g z := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  have hev : f =ᶠ[nhds z] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    exact hfg (Set.Ioo_subset_Icc_self hw)
  exact hev.deriv_eq
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The half-step semigroup factorisation, originally stated only on the
physical interval, holds on a full neighbourhood of every point of that
interval.  At the endpoints this is obtained by reflecting both sides through
the Neumann symmetries about `0` and `1`. -/
theorem intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fun z ↦ intervalFullSemigroupOperator (r / 2)
        (fun w ↦ intervalConjugateKernelOperator (r / 2) Q w) z) =ᶠ[nhds x]
      (fun z ↦ intervalConjugateKernelOperator r Q z) := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator (r / 2) Q z
  let F : ℝ → ℝ := fun z ↦ intervalFullSemigroupOperator (r / 2) B z
  let J : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator r Q z
  have hEqOn : Set.EqOn F J (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp [F, J, B]
    simpa [show r / 2 + r / 2 = r by ring] using
      intervalFullSemigroupOperator_comp_conjugateKernel
        hr2 hr2 hQcont hQint hQbound hz
  have hEqOpen : Set.EqOn F J (Set.Ioo (-1 : ℝ) 2) := by
    intro z hz
    by_cases hz0 : z < 0
    · have hnz : -z ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hz.1, hz.2]
      calc
        F z = F (-z) := by
          dsimp [F]
          exact
            (Chemotaxis.intervalFullSemigroupOperator_even_zero
              (r / 2) B z).symm
        _ = J (-z) := hEqOn hnz
        _ = J z := by
          dsimp [J]
          exact
            Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_zero
              r Q z
    · by_cases hz1 : z ≤ 1
      · exact hEqOn ⟨le_of_not_gt hz0, hz1⟩
      · have htwoz : 2 - z ∈ Set.Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hz.1, hz.2]
        calc
          F z = F (2 - z) := by
            dsimp [F]
            exact
              (Chemotaxis.intervalFullSemigroupOperator_even_one
                (r / 2) B z).symm
          _ = J (2 - z) := hEqOn htwoz
          _ = J z := by
            dsimp [J]
            exact
              Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_one
                r Q z
  have hxOpen : x ∈ Set.Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [hx.1, hx.2]
  filter_upwards [isOpen_Ioo.mem_nhds hxOpen] with z hz
  simpa [F, J, B] using hEqOpen hz
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- After flux IBP, the first derivative of the conjugate operator is itself
differentiable, with second derivative equal to the heat Hessian applied to
the weak flux derivative. -/
theorem intervalConjugateKernelOperator_hasDerivAt_deriv_of_deriv
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ}
    (hQcont : ContinuousOn Q (Set.uIcc (0 : ℝ) 1))
    (hQderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Q (deriv Q z) z)
    (hQderiv_int : IntervalIntegrable (deriv Q) volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    (hQderiv_meas : AEStronglyMeasurable (deriv Q) (intervalMeasure 1))
    {CQd : ℝ} (hQderiv_bound : ∀ z, |deriv Q z| ≤ CQd)
    (x : ℝ) :
    HasDerivAt
      (fun z => deriv (fun w => intervalConjugateKernelOperator r Q w) z)
      (deriv (fun z => deriv
        (fun w => intervalFullSemigroupOperator r (deriv Q) w) z) x) x := by
  have heq : (fun w => intervalConjugateKernelOperator r Q w) =
      fun w => intervalFullSemigroupOperator r (deriv Q) w := by
    funext w
    exact
      Paper2.IntervalConjugateKernelIBP.intervalConjugateKernelOperator_eq_semigroup_deriv
      hr hQcont hQderiv hQderiv_int hQ0 hQ1
  rw [heq]
  exact (Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
    hr hQderiv_meas hQderiv_bound x).differentiableAt.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Cancellative late-time bound for the actual second derivative of a
conjugate-operator slice.  Only interior Holder control of `deriv Q` is needed. -/
theorem intervalConjugateKernelOperator_secondDeriv_abs_le_of_deriv_holder
    {r theta : ℝ} (hr : 0 < r)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) {Q : ℝ → ℝ}
    (hQcont : ContinuousOn Q (Set.uIcc (0 : ℝ) 1))
    (hQderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Q (deriv Q z) z)
    (hQderiv_int : IntervalIntegrable (deriv Q) volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    (hQderiv_meas : AEStronglyMeasurable (deriv Q) (intervalMeasure 1))
    {CQd HQd : ℝ} (hQderiv_bound : ∀ z, |deriv Q z| ≤ CQd)
    (hHQd : 0 ≤ HQd)
    (hQderiv_holder : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |deriv Q a - deriv Q b| ≤ HQd * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun z => deriv
      (fun w => intervalConjugateKernelOperator r Q w) z) x| ≤
      weightedHeatHessConst theta * r ^ (-1 + theta / 2 : ℝ) * HQd := by
  have heq : (fun w => intervalConjugateKernelOperator r Q w) =
      fun w => intervalFullSemigroupOperator r (deriv Q) w := by
    funext w
    exact
      Paper2.IntervalConjugateKernelIBP.intervalConjugateKernelOperator_eq_semigroup_deriv
      hr hQcont hQderiv hQderiv_int hQ0 hQ1
  rw [heq]
  exact Chemotaxis.IntervalNeumannFullKernel.neumannHeatSecondDeriv_interiorCtheta_to_Linfty
    hr htheta0 htheta1 hQderiv_meas hQderiv_bound hHQd
      hQderiv_holder hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- The late-time cancellative Hessian bound extends to the two endpoints by
continuity of the IBP semigroup representative and density of `(0,1)` in
`[0,1]`. -/
theorem intervalConjugateKernelOperator_secondDeriv_abs_le_of_deriv_holder_Icc
    {r theta : ℝ} (hr : 0 < r)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) {Q : ℝ → ℝ}
    (hQcont : ContinuousOn Q (Set.uIcc (0 : ℝ) 1))
    (hQderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Q (deriv Q z) z)
    (hQderiv_int : IntervalIntegrable (deriv Q) volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    (hQderiv_meas : AEStronglyMeasurable (deriv Q) (intervalMeasure 1))
    {CQd HQd : ℝ} (hQderiv_bound : ∀ z, |deriv Q z| ≤ CQd)
    (hHQd : 0 ≤ HQd)
    (hQderiv_holder : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |deriv Q a - deriv Q b| ≤ HQd * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (fun z => deriv
      (fun w => intervalConjugateKernelOperator r Q w) z) x| ≤
      weightedHeatHessConst theta * r ^ (-1 + theta / 2 : ℝ) * HQd := by
  have heq : (fun w => intervalConjugateKernelOperator r Q w) =
      fun w => intervalFullSemigroupOperator r (deriv Q) w := by
    funext w
    exact
      Paper2.IntervalConjugateKernelIBP.intervalConjugateKernelOperator_eq_semigroup_deriv
      hr hQcont hQderiv hQderiv_int hQ0 hQ1
  have hQint : Integrable (deriv Q) (intervalMeasure 1) := by
    have hsimpa := (intervalIntegrable_iff_integrableOn_Icc_of_le
        (by norm_num : (0 : ℝ) ≤ 1)).mp hQderiv_int
    simp only [intervalMeasure, IntervalDomain.intervalSet] at hsimpa ⊢; exact hsimpa
  have hcont : ContinuousOn
      (fun y => |deriv (fun z => deriv
        (fun w => intervalConjugateKernelOperator r Q w) z) y|)
      (Set.Icc (0 : ℝ) 1) := by
    rw [heq]
    exact
      (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
        hr hQint hQderiv_bound).abs
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
    closure_Ioo (by norm_num)
  have hxcl : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [hcl]
    exact hx
  refine le_on_closure (s := Set.Ioo (0 : ℝ) 1)
    (f := fun y => |deriv (fun z => deriv
      (fun w => intervalConjugateKernelOperator r Q w) z) y|)
    (g := fun _ => weightedHeatHessConst theta *
      r ^ (-1 + theta / 2 : ℝ) * HQd) ?_ ?_ continuousOn_const hxcl
  · intro y hy
    exact intervalConjugateKernelOperator_secondDeriv_abs_le_of_deriv_holder
      hr htheta0 htheta1 hQcont hQderiv hQderiv_int hQ0 hQ1
        hQderiv_meas hQderiv_bound hHQd hQderiv_holder hy
  · simpa [hcl] using hcont
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The early-time semigroup split makes the first derivative of a conjugate
slice differentiable without requiring any derivative of the source. -/
theorem intervalConjugateKernelOperator_hasDerivAt_deriv_of_split
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ
      (fun z => deriv (fun w => intervalConjugateKernelOperator r Q w) z) x := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  let F : ℝ → ℝ := fun z => intervalFullSemigroupOperator (r / 2) B z
  let J : ℝ → ℝ := fun z => intervalConjugateKernelOperator r Q z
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
  have hEqOn : Set.EqOn F J (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp [F, J, B]
    simpa [show r / 2 + r / 2 = r by ring] using
      intervalFullSemigroupOperator_comp_conjugateKernel
        hr2 hr2 hQcont hQint hQbound hz
  have hdev : (fun z => deriv F z) =ᶠ[nhds x] fun z => deriv J z :=
    deriv_eventuallyEq_of_eqOn_Icc hEqOn hx
  have hF2 :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      hr2 hBmeas hBbound x
  exact (hdev.hasDerivAt_iff.mp hF2).differentiableAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The early-time half-step factorisation also supplies second
differentiability at the two endpoints, after reflecting its `Icc` equality to
a genuine neighbourhood equality. -/
theorem intervalConjugateKernelOperator_hasDerivAt_deriv_of_split_Icc
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ
      (fun z => deriv (fun w => intervalConjugateKernelOperator r Q w) z) x := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  let F : ℝ → ℝ := fun z => intervalFullSemigroupOperator (r / 2) B z
  let J : ℝ → ℝ := fun z => intervalConjugateKernelOperator r Q z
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
  have hev : F =ᶠ[nhds x] J := by
    simpa [F, J, B] using
      intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc
        hr hQcont hQint hQbound hx
  have hF2 :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      hr2 hBmeas hBbound x
  exact (hev.deriv.hasDerivAt_iff.mp hF2).differentiableAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in
/-- Explicit early-time Hessian bound obtained from the half-step split. -/
theorem intervalConjugateKernelOperator_secondDeriv_abs_le_of_split
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun z => deriv
      (fun w => intervalConjugateKernelOperator r Q w) z) x| ≤
      (5 * Real.sqrt 2 / 2) * (r / 2) ^ (-(1 : ℝ)) *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (r / 2) ^ (-(1 / 2) : ℝ) * CQ) := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  let F : ℝ → ℝ := fun z => intervalFullSemigroupOperator (r / 2) B z
  let J : ℝ → ℝ := fun z => intervalConjugateKernelOperator r Q z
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
  have hEqOn : Set.EqOn F J (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp [F, J, B]
    simpa [show r / 2 + r / 2 = r by ring] using
      intervalFullSemigroupOperator_comp_conjugateKernel
        hr2 hr2 hQcont hQint hQbound hz
  have hdev : (fun z => deriv F z) =ᶠ[nhds x] fun z => deriv J z :=
    deriv_eventuallyEq_of_eqOn_Icc hEqOn hx
  have hsecond_eq : deriv (fun z => deriv J z) x =
      deriv (fun z => deriv F z) x := hdev.deriv_eq.symm
  rw [hsecond_eq]
  exact intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
    hr2 hBmeas hBbound x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in
/-- The explicit early-time Hessian bound is valid on the closed physical
interval by the reflected half-step neighbourhood equality. -/
theorem intervalConjugateKernelOperator_secondDeriv_abs_le_of_split_Icc
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (fun z => deriv
      (fun w => intervalConjugateKernelOperator r Q w) z) x| ≤
      (5 * Real.sqrt 2 / 2) * (r / 2) ^ (-(1 : ℝ)) *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (r / 2) ^ (-(1 / 2) : ℝ) * CQ) := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  let F : ℝ → ℝ := fun z => intervalFullSemigroupOperator (r / 2) B z
  let J : ℝ → ℝ := fun z => intervalConjugateKernelOperator r Q z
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
  have hev : F =ᶠ[nhds x] J := by
    simpa [F, J, B] using
      intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc
        hr hQcont hQint hQbound hx
  have hsecond_eq : deriv (fun z => deriv J z) x =
      deriv (fun z => deriv F z) x := hev.deriv.deriv_eq.symm
  rw [hsecond_eq]
  exact intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
    hr2 hBmeas hBbound x
end Chemotaxis.Paper2
end
end


