-- Prove2me | Definitions.hex_c3.hex_59.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelSpatialC2
-- name    : Chemotaxis_Paper2_IntervalConjugateDuhamelSpatialC2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:41:28.092506+00:00
-- url     : https://prove2.me/theorems/c359a4fa-fedf-5542-a2f5-96062a1f8749
-- title:
--   Spatial regularity of the conjugate Duhamel term on the Neumann interval
-- statement:
--   Let $K_r$ denote the conjugate kernel operator at positive lag $r$ on $[0,1]$ with Neumann boundary conditions at both endpoints. For $t>0$, the auxiliary results give almost-everywhere strong measurability in source time of the second spatial derivative at a fixed spatial point, without assuming joint measurability of the source derivative. They also give continuity of the fixed-lag second spatial derivative on $[0,1]$ under two sets of source hypotheses. The first uses a globally continuous, uniformly bounded source integrable with respect to interval measure. The second uses continuity on $[0,1]$, differentiability on $(0,1)$, and integrability of the derivative on $[0,1]$, together with further hypotheses cut off in the excerpt. For the time-integrated first spatial derivative, an eventual uniform bound on the source derivative gives continuity on $[0,1]$. With bounded source data on the first half of the time interval and the stated late-time source derivative hypotheses of uniform boundedness and Hölder control with $0<\theta<1$, the bundle gives differentiability of the integrated first spatial derivative and integrability of the second spatial derivative in time at every $x\in[0,1]$. Its time integral satisfies
--   $$
--   x\longmapsto\int_0^t \partial_x^2\bigl(K_{t-s}F(s,\cdot)\bigr)(x)\,ds\ \in C([0,1]).
--   $$
--   The excerpts do not display all hypotheses for the time-dependent assertions.
--
--   The bundle supplies the measurability, temporal integrability, and spatial continuity needed to pass from fixed-lag derivatives to the integrated second spatial derivative, with integrability and continuity valid also at the two Neumann endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateDuhamelSpatialC2.lean, lines 27-766, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_81.hex_0f.Def_Chemotaxis_PDE_IntervalParamDerivMeasurable
import Definitions.hex_49.hex_7c.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelSpatialC1
import Definitions.hex_b4.hex_dc.Def_Chemotaxis_Paper2_IntervalConjugateKernelJointMeas
import Definitions.hex_55.hex_25.Def_Chemotaxis_Paper2_IntervalConjugateSemigroupSecondDeriv
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure intervalSet)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalConjugateKernelJointMeas (intervalConjugateKernelOperator_s_param_joint_measurable) in
/-- Fixed-space measurability of the second spatial derivative of a lagged
conjugate-operator family.  No joint measurability of the source derivative is
assumed: two measurable difference-quotient surrogates recover the two actual
spatial derivatives almost everywhere. -/
theorem intervalConjugateKernelOperator_s_dependent_secondDeriv_aestronglyMeasurable_x
    {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    {CQ : ℝ} (hF_bound : ∀ s y, |F s y| ≤ CQ)
    {x : ℝ}
    (hsecond : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      DifferentiableAt ℝ
        (fun z => deriv
          (fun w => intervalConjugateKernelOperator (t - s) (F s) w) z) x) :
    AEStronglyMeasurable
      (fun s => deriv (fun z => deriv
        (fun w => intervalConjugateKernelOperator (t - s) (F s) w) z) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
  let G : ℝ × ℝ → ℝ := fun q =>
    intervalConjugateKernelOperator (t - q.1) (F q.1) q.2
  have hGmeas : Measurable G := by
    have hraw :=
      intervalConjugateKernelOperator_s_param_joint_measurable
        hF_meas
    have hmap : Measurable (fun q : ℝ × ℝ => ((t, q.2), q.1)) :=
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst
    have hsimpa := hraw.comp hmap
    simp only [G] at hsimpa ⊢; exact hsimpa
  let D1 : ℝ × ℝ → ℝ := Chemotaxis.ParamDeriv.diffQuotLimsup G
  let D2 : ℝ × ℝ → ℝ := Chemotaxis.ParamDeriv.diffQuotLimsup D1
  have hD1meas : Measurable D1 := by
    simpa [D1] using Chemotaxis.ParamDeriv.measurable_diffQuotLimsup hGmeas
  have hD2meas : Measurable D2 := by
    simpa [D2] using Chemotaxis.ParamDeriv.measurable_diffQuotLimsup hD1meas
  have hD2x_meas : Measurable (fun s => D2 (s, x)) :=
    hD2meas.comp (measurable_id.prodMk measurable_const)
  refine hD2x_meas.aestronglyMeasurable.congr ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with s hst hs
  rw [Set.uIoc_of_le ht.le] at hs
  have hsIoo : s ∈ Set.Ioo (0 : ℝ) t :=
    ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  have hlag : 0 < t - s := sub_pos.mpr hsIoo.2
  have hD1eq : ∀ z,
      D1 (s, z) = deriv
        (fun w => intervalConjugateKernelOperator (t - s) (F s) w) z := by
    intro z
    have hhas :=
      Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
        hlag (hF_int s) (hF_bound s) z
    have hhas' := hhas.congr_deriv hhas.deriv.symm
    simpa [D1, G] using
      Chemotaxis.ParamDeriv.diffQuotLimsup_eq_of_hasDerivAt hhas'
  have hev : (fun z => D1 (s, z)) =ᶠ[nhds x]
      fun z => deriv
        (fun w => intervalConjugateKernelOperator (t - s) (F s) w) z := by
    exact Filter.Eventually.of_forall hD1eq
  have hD1has : HasDerivAt (fun z => D1 (s, z))
      (deriv (fun z => deriv
        (fun w => intervalConjugateKernelOperator (t - s) (F s) w) z) x) x :=
    (hsecond s hsIoo).hasDerivAt.congr_of_eventuallyEq hev
  have hsur := Chemotaxis.ParamDeriv.diffQuotLimsup_eq_of_hasDerivAt hD1has
  simpa [D2] using hsur
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- Early-lag continuity of the conjugate Hessian on the closed interval.  The
half-step equality is reflected through both Neumann endpoints before taking
two ordinary derivatives. -/
theorem intervalConjugateKernelOperator_secondDeriv_continuousOn_Icc_of_split
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) :
    ContinuousOn
      (fun x ↦ deriv (fun z ↦ deriv
        (fun w ↦ intervalConjugateKernelOperator r Q w) z) x)
      (Set.Icc (0 : ℝ) 1) := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator (r / 2) Q z
  let F : ℝ → ℝ := fun z ↦ intervalFullSemigroupOperator (r / 2) B z
  let J : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator r Q z
  have hBdiff : Differentiable ℝ B := fun z ↦
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hr2 hQint hQbound z).differentiableAt
  have hBint : Integrable B (intervalMeasure 1) := by
    simp only [intervalMeasure, intervalSet]
    exact hBdiff.continuous.continuousOn.integrableOn_Icc
  have hBbound : ∀ z,
      |B z| ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
        (r / 2) ^ (-(1 / 2) : ℝ) * CQ := by
    intro z
    exact Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_abs_le
      hr2 hQint hQbound z
  have hFcont :=
    intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
      hr2 hBint hBbound
  refine hFcont.congr ?_
  intro z hz
  have hev : F =ᶠ[nhds z] J := by
    simpa [F, J, B] using
      intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc
        hr hQcont hQint hQbound hz
  simpa [F, J] using hev.deriv.deriv_eq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- Late-lag continuity of the conjugate Hessian on the closed interval after
the global flux-IBP identity. -/
theorem intervalConjugateKernelOperator_secondDeriv_continuousOn_Icc_of_deriv
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ}
    (hQcont : ContinuousOn Q (Set.uIcc (0 : ℝ) 1))
    (hQderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Q (deriv Q z) z)
    (hQderiv_int : IntervalIntegrable (deriv Q) volume 0 1)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    {CQd : ℝ} (hQderiv_bound : ∀ z, |deriv Q z| ≤ CQd) :
    ContinuousOn
      (fun x ↦ deriv (fun z ↦ deriv
        (fun w ↦ intervalConjugateKernelOperator r Q w) z) x)
      (Set.Icc (0 : ℝ) 1) := by
  have heq : (fun w ↦ intervalConjugateKernelOperator r Q w) =
      fun w ↦ intervalFullSemigroupOperator r (deriv Q) w := by
    funext w
    exact
      Paper2.IntervalConjugateKernelIBP.intervalConjugateKernelOperator_eq_semigroup_deriv
      hr hQcont hQderiv hQderiv_int hQ0 hQ1
  rw [heq]
  have hQint : Integrable (deriv Q) (intervalMeasure 1) := by
    have hsimpa := (intervalIntegrable_iff_integrableOn_Icc_of_le
        (by norm_num : (0 : ℝ) ≤ 1)).mp hQderiv_int
    simp only [intervalMeasure, intervalSet] at hsimpa ⊢; exact hsimpa
  exact
    intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
      hr hQint hQderiv_bound
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalConjugateKernelOperator_s_dependent_deriv_aestronglyMeasurable_xZero) in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t) in
open Chemotaxis.Paper2.IntervalConjugateKernelIBP (intervalConjugateKernelOperator_eq_semigroup_deriv) in
/-- Under an eventual uniform bound on the physical source derivative, the
time-integrated first spatial derivative of the conjugate Duhamel leg is
continuous on `[0,1]`. -/
theorem intervalConjugateDuhamel_firstDeriv_continuousOn_Icc_of_late_deriv_bound
    {t CQ CQd : ℝ} (ht : 0 < t) (hCQ : 0 ≤ CQ) (hCQd : 0 ≤ CQd)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_cont : ∀ s ∈ Set.Ioo (0 : ℝ) t, Continuous (F s))
    (hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F s) (deriv (F s) z) z)
    (hF_deriv_int : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      IntervalIntegrable (deriv (F s)) volume 0 1)
    (hF0 : ∀ s, F s 0 = 0) (hF1 : ∀ s, F s 1 = 0)
    (hF_deriv_bound : ∀ s, t / 2 < s → s < t →
      ∀ z, |deriv (F s) z| ≤ CQd) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) x)
      (Set.Icc (0 : ℝ) 1) := by
  set Cmix : ℝ := 5 * Real.sqrt 2 / 2 with hCmix
  set Cgrad : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant with hCgrad
  set Cearly : ℝ := Cmix * (t / 2) ^ (-(1 : ℝ)) * CQ with hCearly
  set Clate : ℝ := Cgrad * CQd with hClate
  set bound : ℝ → ℝ := fun s ↦
    Cearly + Clate * (t - s) ^ (-(1 / 2) : ℝ) with hbound
  have ht2 : 0 < t / 2 := by positivity
  have hCmix_nn : 0 ≤ Cmix := by rw [hCmix]; positivity
  have hCgrad_nn : 0 ≤ Cgrad := by
    rw [hCgrad]
    exact Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hCearly_nn : 0 ≤ Cearly := by
    rw [hCearly]
    exact mul_nonneg
      (mul_nonneg hCmix_nn (Real.rpow_nonneg ht2.le _)) hCQ
  have hClate_nn : 0 ≤ Clate := by rw [hClate]; exact mul_nonneg hCgrad_nn hCQd
  have hbound_int : IntervalIntegrable bound volume 0 t := by
    rw [hbound]
    have hc : IntervalIntegrable (fun _ : ℝ ↦ Cearly) volume 0 t :=
      intervalIntegrable_const
    exact hc.add
      ((Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul
        Clate)
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  have hmeas : ∀ x, AEStronglyMeasurable
      (fun s ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    intro x
    exact intervalConjugateKernelOperator_s_dependent_deriv_aestronglyMeasurable_xZero
      ht hF_ae hF_int hF_bound x
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) x| ≤
        bound s := by
    intro s hs x hx
    have hlag : 0 < t - s := sub_pos.mpr hs.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · have hlag_ge : t / 2 ≤ t - s := by linarith
      have hp : (t - s) ^ (-(1 : ℝ)) ≤ (t / 2) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht2 hlag_ge (by norm_num)
      have hraw :=
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_deriv_abs_le
          hlag (hF_int s) (hF_bound s) x
      have hearly_bound : |deriv
          (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) x| ≤
          Cearly := by
        refine hraw.trans ?_
        rw [hCearly, hCmix]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp hCmix_nn) hCQ
      rw [hbound]
      exact hearly_bound.trans (le_add_of_nonneg_right
        (mul_nonneg hClate_nn (Real.rpow_nonneg hlag.le _)))
    · have heq : (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) =
          fun z ↦ intervalFullSemigroupOperator (t - s) (deriv (F s)) z := by
        funext z
        exact intervalConjugateKernelOperator_eq_semigroup_deriv
          hlag (hF_cont s hs).continuousOn (hF_deriv s hs)
            (hF_deriv_int s hs) (hF0 s) (hF1 s)
      rw [heq]
      have hraw :=
        intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
          hlag (measurable_deriv (F s)).aestronglyMeasurable
            (hF_deriv_bound s hlate hs.2) x
      have hlate_bound : |deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s) (deriv (F s)) z) x| ≤
          Clate * (t - s) ^ (-(1 / 2) : ℝ) := by
        rw [hClate, hCgrad]
        convert hraw using 1; ring
      rw [hbound]
      exact hlate_bound.trans (le_add_of_nonneg_left hCearly_nn)
  intro x hx
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := bound) ?hF_meas ?h_bound hbound_int ?h_cont
  case hF_meas =>
    exact Filter.Eventually.of_forall hmeas
  case h_bound =>
    filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [hne] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [Real.norm_eq_abs]
    exact hpoint s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩ y hy
  case h_cont =>
    filter_upwards [hne] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hlag : 0 < t - s := sub_pos.mpr hsIoo.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · exact (intervalConjugateKernelOperator_hasDerivAt_deriv_of_split_Icc
        hlag (hF_cont s hsIoo) (hF_int s) (hF_bound s) hx).continuousAt.continuousWithinAt
    · exact (intervalConjugateKernelOperator_hasDerivAt_deriv_of_deriv
        hlag (hF_cont s hsIoo).continuousOn (hF_deriv s hsIoo)
          (hF_deriv_int s hsIoo) (hF0 s) (hF1 s)
          (measurable_deriv (F s)).aestronglyMeasurable
          (hF_deriv_bound s hlate hsIoo.2) x).continuousAt.continuousWithinAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalConjugateKernelOperator_s_dependent_deriv_aestronglyMeasurable_xZero) in
/-- The time integral of the first spatial derivative of a conjugate Duhamel
leg is differentiable.  The early half uses only bounded source data; the late
half uses an integrable Holder bound for the actual weak source derivative. -/
theorem conjugateDuhamel_deriv_and_secondDeriv_integrable_of_late_deriv_holder
    {t theta CQ CQd HQd : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQd : 0 ≤ HQd)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_cont : ∀ s ∈ Set.Ioo (0 : ℝ) t, Continuous (F s))
    (hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F s) (deriv (F s) z) z)
    (hF_deriv_int : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      IntervalIntegrable (deriv (F s)) volume 0 1)
    (hF0 : ∀ s, F s 0 = 0) (hF1 : ∀ s, F s 1 = 0)
    (hF_deriv_bound : ∀ s, t / 2 < s → s < t →
      ∀ z, |deriv (F s) z| ≤ CQd)
    (hF_deriv_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (F s) a - deriv (F s) b| ≤ HQd * |a - b| ^ theta)
    (hfirst_int : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable
        (fun s => deriv
          (fun z => intervalConjugateKernelOperator (t - s) (F s) z) x)
        volume 0 t)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (IntervalIntegrable
        (fun s => deriv (fun y => deriv
          (fun z => intervalConjugateKernelOperator (t - s) (F s) z) y) x)
        volume 0 t) ∧
      HasDerivAt
        (fun y => ∫ s in (0 : ℝ)..t, deriv
          (fun z => intervalConjugateKernelOperator (t - s) (F s) z) y)
        (∫ s in (0 : ℝ)..t, deriv (fun y => deriv
          (fun z => intervalConjugateKernelOperator (t - s) (F s) z) y) x) x := by
  set Cmix : ℝ := 5 * Real.sqrt 2 / 2 with hCmix
  set Cgrad : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant with hCgrad
  set Cearly : ℝ := Cmix * (t / 4) ^ (-(1 : ℝ)) *
    (Cgrad * (t / 4) ^ (-(1 / 2) : ℝ) * CQ) with hCearly
  set Clate : ℝ := weightedHeatHessConst theta * HQd with hClate
  set bound : ℝ → ℝ := fun s =>
    Cearly + Clate * (t - s) ^ (-1 + theta / 2 : ℝ) with hbound
  have ht4 : 0 < t / 4 := by positivity
  have hCmix_nn : 0 ≤ Cmix := by rw [hCmix]; positivity
  have hCgrad_nn : 0 ≤ Cgrad := by
    rw [hCgrad]
    exact Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hCearly_nn : 0 ≤ Cearly := by
    rw [hCearly]
    exact mul_nonneg
      (mul_nonneg hCmix_nn (Real.rpow_nonneg ht4.le _))
      (mul_nonneg (mul_nonneg hCgrad_nn (Real.rpow_nonneg ht4.le _)) hCQ)
  have hClate_nn : 0 ≤ Clate := by
    rw [hClate]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQd
  have hbound_int : IntervalIntegrable bound volume 0 t := by
    rw [hbound]
    have hc : IntervalIntegrable (fun _ : ℝ => Cearly) volume 0 t :=
      intervalIntegrable_const
    exact hc.add
      ((Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Clate)
  let P : ℝ → ℝ → ℝ := fun y s =>
    deriv (fun z => intervalConjugateKernelOperator (t - s) (F s) z) y
  let P' : ℝ → ℝ → ℝ := fun y s =>
    deriv (fun w => deriv
      (fun z => intervalConjugateKernelOperator (t - s) (F s) z) w) y
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  have hP_meas : ∀ y, AEStronglyMeasurable (P y)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    intro y
    exact intervalConjugateKernelOperator_s_dependent_deriv_aestronglyMeasurable_xZero
      ht hF_ae hF_int hF_bound y
  have hsecond : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ
        (fun w => deriv
          (fun z => intervalConjugateKernelOperator (t - s) (F s) z) w) y := by
    intro s hs y hy
    have hlag : 0 < t - s := sub_pos.mpr hs.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · exact intervalConjugateKernelOperator_hasDerivAt_deriv_of_split
        hlag (hF_cont s hs) (hF_int s) (hF_bound s) hy
    · exact (intervalConjugateKernelOperator_hasDerivAt_deriv_of_deriv
        hlag (hF_cont s hs).continuousOn (hF_deriv s hs)
          (hF_deriv_int s hs) (hF0 s) (hF1 s)
          (measurable_deriv (F s)).aestronglyMeasurable
          (hF_deriv_bound s hlate hs.2) y).differentiableAt
  have hP'_meas : AEStronglyMeasurable (P' x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    exact intervalConjugateKernelOperator_s_dependent_secondDeriv_aestronglyMeasurable_x
      ht hF_meas hF_int hF_bound (fun s hs => hsecond s hs x hx)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hDiff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) t →
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun y => P y s) (P' y s) y := by
    filter_upwards [hne] with s hst hs y hy
    rw [Set.uIoc_of_le ht.le] at hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hraw := (hsecond s hsIoo y hy).hasDerivAt
    simpa [P, P'] using hraw.congr_deriv hraw.deriv.symm
  have hBound : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) t →
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, ‖P' y s‖ ≤ bound s := by
    filter_upwards [hne] with s hst hs y hy
    rw [Set.uIoc_of_le ht.le] at hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hlag : 0 < t - s := sub_pos.mpr hsIoo.2
    rw [Real.norm_eq_abs]
    rcases le_or_gt s (t / 2) with hearly | hlate
    · have hhalf_ge : t / 4 ≤ (t - s) / 2 := by linarith
      have hp1 : ((t - s) / 2) ^ (-(1 : ℝ)) ≤
          (t / 4) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht4 hhalf_ge (by norm_num)
      have hp2 : ((t - s) / 2) ^ (-(1 / 2) : ℝ) ≤
          (t / 4) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht4 hhalf_ge (by norm_num)
      have hraw := intervalConjugateKernelOperator_secondDeriv_abs_le_of_split
        hlag (hF_cont s hsIoo) (hF_int s) (hF_bound s) hy
      have hinner :
          Cgrad * ((t - s) / 2) ^ (-(1 / 2) : ℝ) * CQ ≤
            Cgrad * (t / 4) ^ (-(1 / 2) : ℝ) * CQ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp2 hCgrad_nn) hCQ
      have hearly_bound : |P' y s| ≤ Cearly := by
        dsimp [P']
        refine hraw.trans ?_
        rw [hCearly, hCmix, hCgrad]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hp1 hCmix_nn) hinner
          (mul_nonneg (mul_nonneg hCgrad_nn
            (Real.rpow_nonneg (by linarith : 0 ≤ (t - s) / 2) _)) hCQ)
          (mul_nonneg hCmix_nn (Real.rpow_nonneg ht4.le _))
      rw [hbound]
      exact hearly_bound.trans (le_add_of_nonneg_right
        (mul_nonneg hClate_nn (Real.rpow_nonneg hlag.le _)))
    · have hraw := intervalConjugateKernelOperator_secondDeriv_abs_le_of_deriv_holder
        hlag htheta0 htheta1 (hF_cont s hsIoo).continuousOn
          (hF_deriv s hsIoo) (hF_deriv_int s hsIoo) (hF0 s) (hF1 s)
          (measurable_deriv (F s)).aestronglyMeasurable
          (hF_deriv_bound s hlate hsIoo.2) hHQd
          (hF_deriv_holder s hlate hsIoo.2) hy
      have hlate_bound : |P' y s| ≤
          Clate * (t - s) ^ (-1 + theta / 2 : ℝ) := by
        dsimp [P']
        rw [hClate]
        convert hraw using 1; ring
      rw [hbound]
      exact hlate_bound.trans (le_add_of_nonneg_left hCearly_nn)
  have hmeas_evt : ∀ᶠ y in nhds x,
      AEStronglyMeasurable (P y) (volume.restrict (Set.uIoc (0 : ℝ) t)) :=
    Filter.Eventually.of_forall hP_meas
  have hresult := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := t)
    (F := P) (F' := P') (x₀ := x)
    (s := Set.Ioo (0 : ℝ) 1) (bound := bound)
    (hs := isOpen_Ioo.mem_nhds hx)
    (hF_meas := hmeas_evt) (hF_int := hfirst_int x hx)
    (hF'_meas := hP'_meas) (h_bound := hBound)
    (bound_integrable := hbound_int) (h_diff := hDiff)
  exact hresult
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The integrated conjugate Hessian is continuous on the closed physical
interval.  Early lags use the reflected half-step factorisation; late lags use
global flux IBP.  The same integrable early/late dominator remains valid at
the endpoints by the closed slice bounds. -/
theorem intervalConjugateDuhamel_secondDeriv_continuousOn_Icc_of_late_deriv_holder
    {t theta CQ CQd HQd : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQd : 0 ≤ HQd)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_cont : ∀ s ∈ Set.Ioo (0 : ℝ) t, Continuous (F s))
    (hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F s) (deriv (F s) z) z)
    (hF_deriv_int : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      IntervalIntegrable (deriv (F s)) volume 0 1)
    (hF0 : ∀ s, F s 0 = 0) (hF1 : ∀ s, F s 1 = 0)
    (hF_deriv_bound : ∀ s, t / 2 < s → s < t →
      ∀ z, |deriv (F s) z| ≤ CQd)
    (hF_deriv_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (F s) a - deriv (F s) b| ≤ HQd * |a - b| ^ theta) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x)
      (Set.Icc (0 : ℝ) 1) := by
  set Cmix : ℝ := 5 * Real.sqrt 2 / 2 with hCmix
  set Cgrad : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant with hCgrad
  set Cearly : ℝ := Cmix * (t / 4) ^ (-(1 : ℝ)) *
    (Cgrad * (t / 4) ^ (-(1 / 2) : ℝ) * CQ) with hCearly
  set Clate : ℝ := weightedHeatHessConst theta * HQd with hClate
  set bound : ℝ → ℝ := fun s ↦
    Cearly + Clate * (t - s) ^ (-1 + theta / 2 : ℝ) with hbound
  have ht4 : 0 < t / 4 := by positivity
  have hCmix_nn : 0 ≤ Cmix := by rw [hCmix]; positivity
  have hCgrad_nn : 0 ≤ Cgrad := by
    rw [hCgrad]
    exact Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hCearly_nn : 0 ≤ Cearly := by
    rw [hCearly]
    exact mul_nonneg
      (mul_nonneg hCmix_nn (Real.rpow_nonneg ht4.le _))
      (mul_nonneg (mul_nonneg hCgrad_nn (Real.rpow_nonneg ht4.le _)) hCQ)
  have hClate_nn : 0 ≤ Clate := by
    rw [hClate]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQd
  have hbound_int : IntervalIntegrable bound volume 0 t := by
    rw [hbound]
    have hc : IntervalIntegrable (fun _ : ℝ ↦ Cearly) volume 0 t :=
      intervalIntegrable_const
    exact hc.add
      ((Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Clate)
  have hmeas : ∀ x ∈ Set.Icc (0 : ℝ) 1, AEStronglyMeasurable
      (fun s ↦ deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    intro x hx
    have hsecond : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        DifferentiableAt ℝ
          (fun y ↦ deriv
            (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x := by
      intro s hs
      have hlag : 0 < t - s := sub_pos.mpr hs.2
      rcases le_or_gt s (t / 2) with hearly | hlate
      · exact intervalConjugateKernelOperator_hasDerivAt_deriv_of_split_Icc
          hlag (hF_cont s hs) (hF_int s) (hF_bound s) hx
      · exact (intervalConjugateKernelOperator_hasDerivAt_deriv_of_deriv
          hlag (hF_cont s hs).continuousOn (hF_deriv s hs)
            (hF_deriv_int s hs) (hF0 s) (hF1 s)
            (measurable_deriv (F s)).aestronglyMeasurable
            (hF_deriv_bound s hlate hs.2) x).differentiableAt
    exact intervalConjugateKernelOperator_s_dependent_secondDeriv_aestronglyMeasurable_x
      ht hF_meas hF_int hF_bound hsecond
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |deriv (fun y ↦ deriv
          (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x| ≤
          bound s := by
    intro s hs x hx
    have hlag : 0 < t - s := sub_pos.mpr hs.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · have hhalf_ge : t / 4 ≤ (t - s) / 2 := by linarith
      have hp1 : ((t - s) / 2) ^ (-(1 : ℝ)) ≤
          (t / 4) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht4 hhalf_ge (by norm_num)
      have hp2 : ((t - s) / 2) ^ (-(1 / 2) : ℝ) ≤
          (t / 4) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht4 hhalf_ge (by norm_num)
      have hraw := intervalConjugateKernelOperator_secondDeriv_abs_le_of_split_Icc
        hlag (hF_cont s hs) (hF_int s) (hF_bound s) hx
      have hinner :
          Cgrad * ((t - s) / 2) ^ (-(1 / 2) : ℝ) * CQ ≤
            Cgrad * (t / 4) ^ (-(1 / 2) : ℝ) * CQ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp2 hCgrad_nn) hCQ
      have hearly_bound : |deriv (fun y ↦ deriv
          (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x| ≤
          Cearly := by
        refine hraw.trans ?_
        rw [hCearly, hCmix, hCgrad]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hp1 hCmix_nn) hinner
          (mul_nonneg (mul_nonneg hCgrad_nn
            (Real.rpow_nonneg (by linarith : 0 ≤ (t - s) / 2) _)) hCQ)
          (mul_nonneg hCmix_nn (Real.rpow_nonneg ht4.le _))
      rw [hbound]
      exact hearly_bound.trans (le_add_of_nonneg_right
        (mul_nonneg hClate_nn (Real.rpow_nonneg hlag.le _)))
    · have hraw :=
        intervalConjugateKernelOperator_secondDeriv_abs_le_of_deriv_holder_Icc
          hlag htheta0 htheta1 (hF_cont s hs).continuousOn
            (hF_deriv s hs) (hF_deriv_int s hs) (hF0 s) (hF1 s)
            (measurable_deriv (F s)).aestronglyMeasurable
            (hF_deriv_bound s hlate hs.2) hHQd
            (hF_deriv_holder s hlate hs.2) hx
      have hlate_bound : |deriv (fun y ↦ deriv
          (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x| ≤
          Clate * (t - s) ^ (-1 + theta / 2 : ℝ) := by
        rw [hClate]
        convert hraw using 1; ring
      rw [hbound]
      exact hlate_bound.trans (le_add_of_nonneg_left hCearly_nn)
  intro x hx
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := bound) ?hF_meas ?h_bound hbound_int ?h_cont
  case hF_meas =>
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hmeas y hy
  case h_bound =>
    filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [hne] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [Real.norm_eq_abs]
    exact hpoint s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩ y hy
  case h_cont =>
    filter_upwards [hne] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hlag : 0 < t - s := sub_pos.mpr hsIoo.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · exact (intervalConjugateKernelOperator_secondDeriv_continuousOn_Icc_of_split
        hlag (hF_cont s hsIoo) (hF_int s) (hF_bound s)) x hx
    · exact (intervalConjugateKernelOperator_secondDeriv_continuousOn_Icc_of_deriv
        hlag (hF_cont s hsIoo).continuousOn (hF_deriv s hsIoo)
          (hF_deriv_int s hsIoo) (hF0 s) (hF1 s)
          (hF_deriv_bound s hlate hsIoo.2)) x hx
end Chemotaxis.Paper2
end
end


