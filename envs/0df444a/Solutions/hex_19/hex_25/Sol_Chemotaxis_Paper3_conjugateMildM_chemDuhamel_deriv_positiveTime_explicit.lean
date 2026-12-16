-- Prove2me | solution 1 for Chemotaxis.Paper3.conjugateMildM_chemDuhamel_deriv_positiveTime_explicit
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:06:27.513009+00:00
-- url     : https://prove2.me/submissions/d30be561-5607-432a-8d3f-7417f0be4b75

import Definitions.hex_49.hex_7c.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelSpatialC1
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_a8.hex_c3.Thm_Chemotaxis_Paper3_conjugateMildM_chemFlux_positiveTime_holder_explicit

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The already-explicit faithful mild Holder constant is nonnegative under
the natural parameter restrictions. -/
theorem conjugateMildMHolderConstant_nonneg
    (p : CM2Params) {M T theta tau : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) (htau : 0 < tau) :
    0 ≤ conjugateMildMHolderConstant p M T theta tau := by
  let base : ℝ := (2 : ℝ) ^ (1 - theta) * gradSmoothingConst ^ theta
  let CL : ℝ := M * (p.a + p.b * M ^ p.α)
  let CQ : ℝ := M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)))
  let gbase : ℝ := (2 : ℝ) ^ (1 - theta) *
    ((5 * Real.sqrt 2 / 2) ^ theta *
      heatGradientLinftyLinftyConstant ^ (1 - theta))
  let UB_L : ℝ := T ^ (-(theta / 2) + 1) / (-(theta / 2) + 1)
  let UB_Q : ℝ := T ^ (-((1 + theta) / 2) + 1) /
    (-((1 + theta) / 2) + 1)
  have hbase : 0 ≤ base := by
    dsimp [base]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg gradSmoothingConst_nonneg _)
  have hCL : 0 ≤ CL := by
    dsimp [CL]
    exact mul_nonneg hM
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM _)))
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (Real.rpow_nonneg hM _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
  have hgbase : 0 ≤ gbase := by
    dsimp [gbase]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg heatGradientLinftyLinftyConstant_nonneg _))
  have hUBL : 0 ≤ UB_L := by
    dsimp [UB_L]
    exact div_nonneg (Real.rpow_nonneg hT _) (by linarith)
  have hUBQ : 0 ≤ UB_Q := by
    dsimp [UB_Q]
    exact div_nonneg (Real.rpow_nonneg hT _) (by linarith)
  unfold conjugateMildMHolderConstant
  dsimp only
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (mul_nonneg hbase hM)
        (Real.rpow_nonneg htau.le _))
      (mul_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg hgbase hCQ) hUBQ)))
    (mul_nonneg (mul_nonneg hbase hCL) hUBL)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemFluxMPositiveTimeHolderConstant_nonneg
    (p : CM2Params) {c M T theta tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (hthetaHalf : theta < 1 / 2)
    (htau : 0 < tau) :
    0 ≤ paper3ChemFluxMPositiveTimeHolderConstant
      p c M T theta tau := by
  have htheta1 : theta < 1 := by linarith
  let Hu := conjugateMildMHolderConstant p M T theta tau
  let G := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let Hg := (2 : ℝ) ^ (1 - theta) *
      Real.sqrt (∑' k : ℕ,
        (Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverGradHolderWeight
          p theta k) ^ 2) * (2 * (p.ν * M ^ p.γ))
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  have hHu : 0 ≤ Hu := by
    simpa [Hu] using conjugateMildMHolderConstant_nonneg
      p hM hT htheta0 htheta1 htau
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hHg : 0 ≤ Hg := by
    dsimp [Hg]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLm : 0 ≤ Lm := by
    dsimp [Lm]
    exact powerLip_nonneg p.hm hc hcM
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg hM _
  unfold paper3ChemFluxMPositiveTimeHolderConstant
  dsimp only
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hLm hHu) hG)
      (mul_nonneg hA hHg))
    (mul_nonneg (mul_nonneg (mul_nonneg hA hG) p.hβ) hG)
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {theta tau : ℝ} (htheta0 : 0 < theta)
    (hthetaHalf : theta < 1 / 2) (htau : 0 < tau) :
    ∀ t, tau ≤ t → t ≤ D.T → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) x| ≤
        paper3ChemDuhamelMDerivPositiveTimeConstant
          p D.c D.M D.T theta tau := by
  have hcM : D.c ≤ D.M := D.floor_le_bound
  let CQ := D.M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * D.M ^ p.γ)))
  let HQ := paper3ChemFluxMPositiveTimeHolderConstant
    p D.c D.M D.T theta (tau / 2)
  let F : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ D.T then chemFluxMLifted p (D.u s) y else 0
  let Cmix := 5 * Real.sqrt 2 / 2
  let Clate := 2 * HQ * weightedHeatHessConst theta
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (Real.rpow_nonneg D.hM.le _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _))))
  have hHQ : 0 ≤ HQ := by
    simpa [HQ] using paper3ChemFluxMPositiveTimeHolderConstant_nonneg
      p D.hc hcM D.hM.le D.hT.le htheta0 hthetaHalf
        (by positivity : 0 < tau / 2)
  have hCmix : 0 ≤ Cmix := by dsimp [Cmix]; positivity
  have hClate : 0 ≤ Clate := by
    dsimp [Clate]
    exact mul_nonneg (mul_nonneg (by norm_num) hHQ)
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta)
  have hFeq : ∀ {s : ℝ}, 0 < s → s ≤ D.T →
      F s = chemFluxMLifted p (D.u s) := by
    intro s hs0 hsT
    funext y
    simp [F, hs0, hsT]
  have hFbound : ∀ s y, |F s y| ≤ CQ := by
    intro s y
    dsimp [F]
    split_ifs with hs
    · dsimp [CQ]
      exact chemFluxMLifted_abs_le_of_pos_slice p D.hc hcM
        (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
          (D.hcont s hs.1 hs.2) y
    · simpa using hCQ
  have hFmeas : Measurable (Function.uncurry F) := by
    have hbase := chemFluxMLifted_uncurry_measurable
      (p := p) (u := D.u) D.hmeas
    dsimp [F]
    refine Measurable.ite ?_ hbase measurable_const
    exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isClosed_Iic.preimage continuous_fst).measurableSet)
  have hFint : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    intro s
    dsimp [F]
    split_ifs with hs
    · exact chemFluxMLifted_integrable_of_pos_slice p D.hc hcM
        (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
          (D.hcont s hs.1 hs.2)
    · simp
  have hF0 : ∀ s, F s 0 = 0 := by
    intro s
    dsimp [F]
    split_ifs
    · exact chemFluxMLifted_endpoint_zero p (D.u s)
    · rfl
  have hF1 : ∀ s, F s 1 = 0 := by
    intro s
    dsimp [F]
    split_ifs
    · exact chemFluxMLifted_endpoint_one p (D.u s)
    · rfl
  intro t htauT htT x hx
  have ht : 0 < t := lt_of_lt_of_le htau htauT
  have ht2 : 0 < t / 2 := by positivity
  have hFcont : ∀ s, t / 2 < s → s < t →
      ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) := by
    intro s hs2 hst
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hFeq hs0 hsT]
    exact chemFluxMLifted_continuousOn_Icc_of_pos_slice p D.hc hcM
      (D.hbound s hs0 hsT) (D.hfloor s hs0 hsT) (D.hcont s hs0 hsT)
  have hFholder : ∀ s, t / 2 < s → s < t →
      ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      |F s a - F s b| ≤ HQ * |a - b| ^ theta := by
    intro s hs2 hst a b ha hb
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hFeq hs0 hsT]
    simpa [HQ] using conjugateMildM_chemFlux_positiveTime_holder_explicit
      D hu₀ hu₀_meas htheta0 hthetaHalf
        (by positivity : 0 < tau / 2) s
        ⟨by linarith [htauT], hsT⟩ a b ha hb
  have hraw :=
    IntervalNeumannFullKernel.intervalConjugateDuhamel_deriv_integral_abs_le_of_late_holder
      ht htheta0 (by linarith : theta < 1) hCQ hHQ hFmeas hFint hFbound
        hFcont hFholder hF0 hF1 x hx
  have heqDeriv :
      (∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) x) =
      ∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (F s) z) x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hFeq hs.1 (hs.2.trans htT)]
  rw [heqDeriv]
  refine hraw.trans ?_
  have hpow : (t / 2) ^ (-(1 : ℝ)) ≤
      (tau / 2) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hearly : Cmix * (t / 2) ^ (-(1 : ℝ)) * CQ * t ≤
      Cmix * (tau / 2) ^ (-(1 : ℝ)) * CQ * D.T := by
    have hA : Cmix * (t / 2) ^ (-(1 : ℝ)) * CQ ≤
        Cmix * (tau / 2) ^ (-(1 : ℝ)) * CQ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hCmix) hCQ
    exact mul_le_mul hA htT ht.le
      (mul_nonneg (mul_nonneg hCmix
        (Real.rpow_nonneg (by positivity : 0 ≤ tau / 2) _)) hCQ)
  have htpow : t ^ (theta / 2 : ℝ) ≤ D.T ^ (theta / 2 : ℝ) :=
    Real.rpow_le_rpow ht.le htT (by linarith)
  have hlate : Clate * (t ^ (theta / 2 : ℝ) / (theta / 2)) ≤
      Clate * (D.T ^ (theta / 2 : ℝ) / (theta / 2)) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right htpow (by linarith)) hClate
  unfold paper3ChemDuhamelMDerivPositiveTimeConstant
  dsimp only
  exact add_le_add hearly hlate
