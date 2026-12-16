-- Prove2me | Definitions.hex_d1.hex_e2.Def_Chemotaxis_Paper2_IntervalFullDuhamelSpatialC2
-- name    : Chemotaxis_Paper2_IntervalFullDuhamelSpatialC2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:56:01.683853+00:00
-- url     : https://prove2.me/theorems/d1e231f5-6c41-5fad-8471-47fd01a44f68
-- title:
--   Second spatial regularity of Neumann Duhamel terms under late Hölder control
-- statement:
--   Let $S$ be the heat operator on $[0,1]$ with homogeneous Neumann boundary conditions. At each positive lag, the auxiliary cancellation estimate for the second spatial derivative, under spatial boundedness, integrability and interior Hölder control of exponent $0<\theta<1$, holds up to both endpoints. Fix $t>0$ and let $F$ be jointly measurable on $\mathbb R^2$, with each spatial slice integrable on $[0,1]$. Suppose $|F(s,y)|\le C$ for every $s,y\in\mathbb R$, where $C\ge 0$. The time integral of the first spatial derivative of $S(t-s)F(s,\cdot)$ is continuous on $[0,1]$ without a Hölder assumption. If the spatial slices have uniform Hölder control of exponent $0<\theta<1$ with constant $H\ge 0$ on the late half of the time interval, then for $x\in(0,1)$ the second-derivative integrand is integrable in time on $[0,t]$ and
--
--   $$\frac{d}{dx}\left[\int_0^t \partial_x(S(t-s)F(s,\cdot))(x)\,ds\right]=\int_0^t \partial_x^2(S(t-s)F(s,\cdot))(x)\,ds.$$
--
--   The integrated second derivative is continuous on $[0,1]$. The derivative identity is also stated separately from the time-integrability conclusion.
--
--   These results identify the second spatial derivative of the Duhamel term in the interior and give continuity of the integrated Hessian up to both Neumann endpoints, with spatial Hölder control required only near the terminal time.
-- source:
--   Chemotaxis/Paper2/IntervalFullDuhamelSpatialC2.lean, lines 23-402, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_52.hex_a6.Def_Chemotaxis_PDE_Interval_IntervalFullKernelLeibniz
import Definitions.hex_92.hex_89.Def_Chemotaxis_PDE_Interval_IntervalGradDuhamelBound
import Definitions.hex_58.hex_9c.Def_Chemotaxis_Paper2_ChemMildInterchange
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
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- The interior cancellative Hessian estimate extends to the two endpoints.
The semigroup Hessian is continuous on `[0,1]` for bounded measurable data,
and `(0,1)` is dense there. -/
theorem intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
    {r theta : ℝ} (hr : 0 < r)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    {F : ℝ → ℝ} (hF_int : Integrable F (intervalMeasure 1))
    {CQ HQ : ℝ} (hF_bound : ∀ y, |F y| ≤ CQ) (hHQ : 0 ≤ HQ)
    (hF_holder : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |F a - F b| ≤ HQ * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (fun y ↦ deriv
      (fun z ↦ intervalFullSemigroupOperator r F z) y) x| ≤
      weightedHeatHessConst theta * r ^ (-1 + theta / 2 : ℝ) * HQ := by
  have hcont :=
    (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
      hr hF_int hF_bound).abs
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
    closure_Ioo (by norm_num)
  have hxcl : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [hcl]
    exact hx
  refine le_on_closure (s := Set.Ioo (0 : ℝ) 1)
    (f := fun y ↦ |deriv (fun w ↦ deriv
      (fun z ↦ intervalFullSemigroupOperator r F z) w) y|)
    (g := fun _ ↦ weightedHeatHessConst theta *
      r ^ (-1 + theta / 2 : ℝ) * HQ) ?_ ?_ continuousOn_const hxcl
  · intro y hy
    exact Chemotaxis.IntervalNeumannFullKernel.neumannHeatSecondDeriv_interiorCtheta_to_Linfty
      hr htheta0 htheta1 hF_int.aestronglyMeasurable hF_bound hHQ hF_holder hy
  · simpa [hcl] using hcont
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero) in
/-- For a bounded measurable source family, the time-integrated first spatial
derivative of the full Neumann semigroup is continuous on `[0,1]`. -/
theorem intervalFullDuhamel_firstDeriv_continuousOn_Icc_of_bounded
    {t CQ : ℝ} (ht : 0 < t) (hCQ : 0 ≤ CQ)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) x)
      (Set.Icc (0 : ℝ) 1) := by
  have _ := hCQ
  set Cgrad : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant with hCgrad
  set bound : ℝ → ℝ := fun s ↦
    Cgrad * (t - s) ^ (-(1 / 2) : ℝ) * CQ with hbound
  have hbound_int : IntervalIntegrable bound volume 0 t := by
    rw [hbound]
    exact
      ((Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul
        Cgrad).mul_const CQ
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  have hmeas : ∀ x, AEStronglyMeasurable
      (fun s ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    intro x
    exact intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero
      ht hF_ae hF_int hF_bound x
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  intro x hx
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := bound) ?hF_meas ?h_bound hbound_int ?h_cont
  case hF_meas =>
    exact Filter.Eventually.of_forall hmeas
  case h_bound =>
    filter_upwards [self_mem_nhdsWithin] with y _hy
    filter_upwards [hne] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hlag : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    rw [Real.norm_eq_abs, hbound, hCgrad]
    exact
      IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
      hlag (hF_int s).aestronglyMeasurable (hF_bound s) y
  case h_cont =>
    filter_upwards [hne] with s hst hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hlag : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    exact
      (IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_continuous_of_bounded
        hlag (hF_int s).aestronglyMeasurable (hF_bound s)).continuousWithinAt
open Chemotaxis.IntervalNeumannFullKernel (intervalFullCoupledDuhamel_grad_integrand_intervalIntegrable) in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero) in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in
/-- The time integral of the first spatial derivative of a full-semigroup
Duhamel leg is differentiable when the source is uniformly Holder only on the
late half of the time interval. -/
theorem intervalFullDuhamel_deriv_hasDerivAt_and_secondDeriv_intervalIntegrable_of_late_holder
    {t theta CQ HQ : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQ : 0 ≤ HQ)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |F s a - F s b| ≤ HQ * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (IntervalIntegrable
        (fun s ↦ deriv (fun y ↦ deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
        volume 0 t ∧
      HasDerivAt
        (fun y ↦ ∫ s in (0 : ℝ)..t, deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y)
        (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
        x) := by
  set Cmix : ℝ := 5 * Real.sqrt 2 / 2 with hCmix
  set Cearly : ℝ := Cmix * (t / 2) ^ (-(1 : ℝ)) * CQ with hCearly
  set Clate : ℝ := weightedHeatHessConst theta * HQ with hClate
  set bound : ℝ → ℝ := fun s ↦
    Cearly + Clate * (t - s) ^ (-1 + theta / 2 : ℝ) with hbound
  have ht2 : 0 < t / 2 := by positivity
  have hCmix_nn : 0 ≤ Cmix := by rw [hCmix]; positivity
  have hCearly_nn : 0 ≤ Cearly := by
    rw [hCearly]
    exact mul_nonneg
      (mul_nonneg hCmix_nn (Real.rpow_nonneg ht2.le _)) hCQ
  have hClate_nn : 0 ≤ Clate := by
    rw [hClate]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQ
  have hbound_int : IntervalIntegrable bound volume 0 t := by
    rw [hbound]
    have hc : IntervalIntegrable (fun _ : ℝ ↦ Cearly) volume 0 t :=
      intervalIntegrable_const
    exact hc.add
      ((Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Clate)
  let P : ℝ → ℝ → ℝ := fun y s ↦
    deriv (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y
  let P' : ℝ → ℝ → ℝ := fun y s ↦
    deriv (fun w ↦ deriv
      (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) w) y
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  have hP_meas : ∀ y, AEStronglyMeasurable (P y)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    intro y
    exact intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero
      ht hF_ae hF_int hF_bound y
  have hP'_meas : AEStronglyMeasurable (P' x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    exact intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
      ht hF_ae hF_int hF_bound x
  have hgrad_bound_int : IntervalIntegrable
      (fun s : ℝ ↦
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          CQ * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    rw [show (fun s : ℝ ↦
          Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
            CQ * (t - s) ^ (-(1 / 2 : ℝ))) =
        (fun s : ℝ ↦
          (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant * CQ) *
            (t - s) ^ (-(1 / 2 : ℝ))) by
      funext s
      ring]
    exact (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul _
  have hfirst_int : ∀ y, IntervalIntegrable (P y) volume 0 t := by
    intro y
    exact intervalFullCoupledDuhamel_grad_integrand_intervalIntegrable
      ht hF_int hCQ hF_bound y (hP_meas y) hgrad_bound_int
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hDiff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) t →
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ P y s) (P' y s) y := by
    filter_upwards [hne] with s hst hs y hy
    rw [Set.uIoc_of_le ht.le] at hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hlag : 0 < t - s := sub_pos.mpr hsIoo.2
    have hraw :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
        hlag (hF_int s).aestronglyMeasurable (hF_bound s) y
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
    · have hlag_ge : t / 2 ≤ t - s := by linarith
      have hp : (t - s) ^ (-(1 : ℝ)) ≤ (t / 2) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht2 hlag_ge (by norm_num)
      have hraw :=
        intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
          hlag (hF_int s).aestronglyMeasurable (hF_bound s) y
      have hearly_bound : |P' y s| ≤ Cearly := by
        dsimp [P']
        refine hraw.trans ?_
        rw [hCearly, hCmix]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp hCmix_nn) hCQ
      rw [hbound]
      exact hearly_bound.trans (le_add_of_nonneg_right
        (mul_nonneg hClate_nn (Real.rpow_nonneg hlag.le _)))
    · have hraw :=
        Chemotaxis.IntervalNeumannFullKernel.neumannHeatSecondDeriv_interiorCtheta_to_Linfty
          hlag htheta0 htheta1 (hF_int s).aestronglyMeasurable
            (hF_bound s) hHQ (hF_holder s hlate hsIoo.2)
            hy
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
    (hF_meas := hmeas_evt) (hF_int := hfirst_int x)
    (hF'_meas := hP'_meas) (h_bound := hBound)
    (bound_integrable := hbound_int) (h_diff := hDiff)
  exact hresult
/-- Derivative-only compatibility wrapper for
`intervalFullDuhamel_deriv_hasDerivAt_and_secondDeriv_intervalIntegrable_of_late_holder`. -/
theorem intervalFullDuhamel_deriv_hasDerivAt_of_late_holder
    {t theta CQ HQ : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQ : 0 ≤ HQ)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |F s a - F s b| ≤ HQ * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun y ↦ ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y)
      (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      x :=
  (intervalFullDuhamel_deriv_hasDerivAt_and_secondDeriv_intervalIntegrable_of_late_holder
    ht htheta0 htheta1 hCQ hHQ hF_meas hF_int hF_bound hF_holder hx).2
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- The integrated Hessian is continuous up to both endpoints.  The only new
ingredient beyond the open-interval theorem is closure of its pointwise
dominating estimate from `Ioo` to `Icc`. -/
theorem intervalFullDuhamel_secondDeriv_continuousOn_Icc_of_late_holder
    {t theta CQ HQ : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQ : 0 ≤ HQ)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |F s a - F s b| ≤ HQ * |a - b| ^ theta) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      (Set.Icc (0 : ℝ) 1) := by
  set Cmix : ℝ := 5 * Real.sqrt 2 / 2 with hCmix
  set Cearly : ℝ := Cmix * (t / 2) ^ (-(1 : ℝ)) * CQ with hCearly
  set Clate : ℝ := weightedHeatHessConst theta * HQ with hClate
  set bound : ℝ → ℝ := fun s ↦
    Cearly + Clate * (t - s) ^ (-1 + theta / 2 : ℝ) with hbound
  have ht2 : 0 < t / 2 := by positivity
  have hCmix_nn : 0 ≤ Cmix := by rw [hCmix]; positivity
  have hCearly_nn : 0 ≤ Cearly := by
    rw [hCearly]
    exact mul_nonneg
      (mul_nonneg hCmix_nn (Real.rpow_nonneg ht2.le _)) hCQ
  have hClate_nn : 0 ≤ Clate := by
    rw [hClate]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQ
  have hbound_int : IntervalIntegrable bound volume 0 t := by
    rw [hbound]
    have hc : IntervalIntegrable (fun _ : ℝ ↦ Cearly) volume 0 t :=
      intervalIntegrable_const
    exact hc.add
      ((Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Clate)
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  have hmeas : ∀ x, AEStronglyMeasurable
      (fun s ↦ deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    intro x
    exact intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
      ht hF_ae hF_int hF_bound x
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |deriv (fun y ↦ deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x| ≤
          bound s := by
    intro s hs x hx
    have hlag : 0 < t - s := sub_pos.mpr hs.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · have hlag_ge : t / 2 ≤ t - s := by linarith
      have hp : (t - s) ^ (-(1 : ℝ)) ≤ (t / 2) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht2 hlag_ge (by norm_num)
      have hraw :=
        intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
          hlag (hF_int s).aestronglyMeasurable (hF_bound s) x
      have hearly_bound : |deriv (fun y ↦ deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x| ≤
          Cearly := by
        refine hraw.trans ?_
        rw [hCearly, hCmix]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp hCmix_nn) hCQ
      rw [hbound]
      exact hearly_bound.trans (le_add_of_nonneg_right
        (mul_nonneg hClate_nn (Real.rpow_nonneg hlag.le _)))
    · have hraw :=
        intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
          hlag htheta0 htheta1 (hF_int s) (hF_bound s) hHQ
            (hF_holder s hlate hs.2) hx
      have hlate_bound : |deriv (fun y ↦ deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x| ≤
          Clate * (t - s) ^ (-1 + theta / 2 : ℝ) := by
        rw [hClate]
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
    have hlag : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    exact
      (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
        hlag (hF_int s) (hF_bound s)) x hx
end Chemotaxis.Paper2
end
end


