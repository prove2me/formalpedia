-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainMSupToStrongBasinEntry
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:52.797059+00:00
-- url     : https://prove2.me/submissions/cf85b032-522d-48a3-b470-d81b81bb1e3e

import Definitions.hex_4b.hex_94.Def_Chemotaxis_PDE_Interval_FractionalPowerInterpolation
import Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
import Definitions.hex_38.hex_ab.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBasinEntry
import Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
import Definitions.hex_74.hex_50.Def_Chemotaxis_Paper3_IntervalDomainStrongBasinEntryGeneralM
import Mathlib
import Theorems.hex_f2.hex_72.Thm_Chemotaxis_Paper3_intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
import Theorems.hex_33.hex_bf.Thm_Chemotaxis_Paper3_weakRestartM_target_uniform_X2Rho_of_solution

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
theorem chemFluxMLipschitzConstant_nonneg
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) :
    0 ≤ chemFluxMLipschitzConstant p c M := by
  have hM : 0 ≤ M := hc.le.trans hcM
  have hLm : 0 ≤ powerLip p.m c M := powerLip_nonneg p.hm hc hcM
  have hLγ : 0 ≤ powerLip p.γ c M := powerLip_nonneg p.hγ hc hcM
  unfold chemFluxMLipschitzConstant
  have hBG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  have hLR : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  exact add_nonneg
    (add_nonneg (mul_nonneg hLm hBG)
      (mul_nonneg (Real.rpow_nonneg hM _) hLG))
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hM _) hBG) p.hβ) hLR)
end Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3FluxExpansionPowerFactor_one_le (p : CM2Params) (uStar : ℝ) :
    1 ≤ paper3FluxExpansionPowerFactor p uStar := by
  exact le_max_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3FluxExpansionPowerCeiling_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < paper3FluxExpansionPowerCeiling p uStar := by
  unfold paper3FluxExpansionPowerCeiling
  have hR : 0 ≤ 3 * uStar / 2 := by positivity
  linarith [Real.rpow_nonneg hR p.m]
end
end Chemotaxis.Paper3
end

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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemDuhamelMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T theta tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (hthetaHalf : theta < 1 / 2)
    (htau : 0 < tau) :
    0 ≤ paper3ChemDuhamelMDerivPositiveTimeConstant
      p c M T theta tau := by
  let CQ := M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)))
  let HQ := paper3ChemFluxMPositiveTimeHolderConstant
    p c M T theta (tau / 2)
  let Cmix := 5 * Real.sqrt 2 / 2
  let Clate := 2 * HQ * weightedHeatHessConst theta
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (Real.rpow_nonneg hM _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
  have hHQ : 0 ≤ HQ := by
    simpa [HQ] using paper3ChemFluxMPositiveTimeHolderConstant_nonneg
      p hc hcM hM hT htheta0 hthetaHalf
        (by positivity : 0 < tau / 2)
  have hCmix : 0 ≤ Cmix := by dsimp [Cmix]; positivity
  have hClate : 0 ≤ Clate := by
    dsimp [Clate]
    exact mul_nonneg (mul_nonneg (by norm_num) hHQ)
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta)
  unfold paper3ChemDuhamelMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg hCmix
        (Real.rpow_nonneg (by positivity : 0 ≤ tau / 2) _)) hCQ) hT)
    (mul_nonneg hClate
      (div_nonneg (Real.rpow_nonneg hT _) (by linarith)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3MildMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (htau : 0 < tau) :
    0 ≤ paper3MildMDerivPositiveTimeConstant p c M T tau := by
  let Cchem := paper3ChemDuhamelMDerivPositiveTimeConstant
    p c M T (1 / 4) tau
  let Cinit := heatGradientLinftyLinftyConstant *
    tau ^ (-(1 / 2) : ℝ) * M
  let CL := M * (p.a + p.b * M ^ p.α)
  let Creact := heatGradientLinftyLinftyConstant *
    (2 * Real.sqrt T) * CL
  have hCchem : 0 ≤ Cchem := by
    simpa [Cchem] using paper3ChemDuhamelMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT (by norm_num) (by norm_num) htau
  have hCinit : 0 ≤ Cinit := by
    dsimp [Cinit]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (Real.rpow_nonneg htau.le _)) hM
  have hCL : 0 ≤ CL := by
    dsimp [CL]
    exact mul_nonneg hM
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM _)))
  have hCreact : 0 ≤ Creact := by
    dsimp [Creact]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg T))) hCL
  unfold paper3MildMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg (add_nonneg hCinit
    (mul_nonneg (abs_nonneg _) hCchem)) hCreact
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemFluxMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (htau : 0 < tau) :
    0 ≤ paper3ChemFluxMDerivPositiveTimeConstant p c M T tau := by
  let CU := paper3MildMDerivPositiveTimeConstant p c M T tau
  let G0 := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let L0 := Chemotaxis.IntervalResolverWeakBounds.resolverWeakLapBound p M
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  have hCU : 0 ≤ CU := by
    simpa [CU] using paper3MildMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT htau
  have hG0 : 0 ≤ G0 := by
    dsimp [G0]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hL0 : 0 ≤ L0 := by
    dsimp [L0, Chemotaxis.IntervalResolverWeakBounds.resolverWeakLapBound,
      Chemotaxis.IntervalResolverWeakBounds.resolverWeakValueBound]
    exact add_nonneg
      (mul_nonneg p.hμ.le
        (mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num)
            (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))))
      (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))
  have hLm : 0 ≤ Lm := by
    dsimp [Lm]
    exact powerLip_nonneg p.hm hc hcM
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg hM _
  unfold paper3ChemFluxMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hLm hCU) hG0)
      (mul_nonneg hA hL0))
    (mul_nonneg (mul_nonneg (mul_nonneg hA hG0) p.hβ) hG0)
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupConeFloor_pos
    {uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainMWeakSupConeFloor uStar := by
  simp [intervalDomainMWeakSupConeFloor]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupConeFloor_le_ceiling
    {uStar : ℝ} (huStar : 0 < uStar) :
    intervalDomainMWeakSupConeFloor uStar ≤
      intervalDomainMWeakSupConeCeiling uStar := by
  simp [intervalDomainMWeakSupConeFloor,
    intervalDomainMWeakSupConeCeiling]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupChemLipschitzConstant_nonneg
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 ≤ intervalDomainMWeakSupChemLipschitzConstant p uStar := by
  exact chemFluxMLipschitzConstant_nonneg p
    (intervalDomainMWeakSupConeFloor_pos huStar)
    (intervalDomainMWeakSupConeFloor_le_ceiling huStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A datum-independent faithful contraction window. -/
theorem exists_intervalDomainMWeakSupContractionWindow
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    ∃ T > 0, ∃ CL > 0,
      (∀ r s : ℝ,
        |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
        |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
        |r * (p.a - p.b * r ^ p.α) -
          s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|) ∧
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4 := by
  let CQ := intervalDomainMWeakSupChemLipschitzConstant p uStar
  have hM : 0 < intervalDomainMWeakSupConeCeiling uStar := by
    dsimp [intervalDomainMWeakSupConeCeiling]
    linarith
  obtain ⟨CL, hCL, hCLlip⟩ :=
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lipschitz p hM
  let A := |p.χ₀| * heatGradientLinftyLinftyConstant * 2 * CQ
  have hCQ : 0 ≤ CQ := by
    simpa [CQ] using
      intervalDomainMWeakSupChemLipschitzConstant_nonneg p huStar
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (abs_nonneg _)
          heatGradientLinftyLinftyConstant_nonneg)
        (by norm_num)) hCQ
  obtain ⟨T, hT, hsmall⟩ :=
    exists_small_contraction_time_target hA hCL.le
      (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨T, hT, CL, hCL, hCLlip, ?_⟩
  have heq : intervalDomainMWeakSupContractionCoefficient p uStar CL T =
      A * Real.sqrt T + CL * T := by
    dsimp [intervalDomainMWeakSupContractionCoefficient, A, CQ]
    ring
  rw [heq]
  simpa [mul_comm] using hsmall
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Global faithful-orbit wrapper around the finite-horizon theorem. -/
theorem intervalDomainMWeakSupRestartWindowData_of_contraction
    (p : CM2Params) {uStar vStar T CL delta : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hT : 0 < T) (hCL : 0 < CL)
    (hCLlip : ∀ r s : ℝ,
      |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |r * (p.a - p.b * r ^ p.α) -
        s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|)
    (hcontract :
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4)
    (hdelta : 0 < delta) (hdeltaStar : delta ≤ uStar / 16)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hclose : SupCloseToConstant intervalDomainM u₀ uStar delta)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    Nonempty (IntervalDomainMWeakSupRestartWindowData
      p uStar T delta u) := by
  let H : ℝ := 2 * T + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have hHT : 5 * T / 4 < H := by dsimp [H]; linarith
  exact intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
    p heq hT hCL hCLlip hcontract hdelta hdeltaStar hu₀ hclose
      (hglobal H hH) hHT htrace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform faithful general-`m` weak-sup restart window, with lifespan chosen
only from the equation and the equilibrium. -/
theorem exists_intervalDomainMWeakSupRestartWindow
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    ∃ T > 0, ∀ delta, 0 < delta → delta ≤ uStar / 16 →
      ∀ u₀ : intervalDomainPoint → ℝ,
        PositiveInitialDatum intervalDomainM u₀ →
        SupCloseToConstant intervalDomainM u₀ uStar delta →
        ∀ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2GlobalClassicalSolution intervalDomainM p u v →
          InitialTrace intervalDomainM u₀ u →
          Nonempty (IntervalDomainMWeakSupRestartWindowData
            p uStar T delta u) := by
  obtain ⟨T, hT, CL, hCL, hCLlip, hcontract⟩ :=
    exists_intervalDomainMWeakSupContractionWindow p heq.u_pos
  refine ⟨T, hT, ?_⟩
  intro delta hdelta hdeltaStar u₀ hu₀ hclose u v hglobal htrace
  exact intervalDomainMWeakSupRestartWindowData_of_contraction
    p heq hT hCL hCLlip hcontract hdelta hdeltaStar
      hu₀ hclose hglobal htrace
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos
    (p : CM2Params) (sigma : ℝ) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := by
  unfold intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM
  apply lt_min
  · exact intervalDomainX2SigmaLocalNemytskiiRadius_pos huStar
  · apply one_div_pos.mpr
    exact mul_pos
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar))
      (intervalDomainX2SigmaC1Envelope_pos sigma)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
    (p : CM2Params) (sigma uStar vStar : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    0 < intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
      p sigma uStar vStar heq := by
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hC : 0 < Csignal := by
    simpa [Csignal] using
      paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hKlog : 0 < Klog := by
    simpa [Klog] using paper3UniformLogisticTaylorConstant_pos p heq
  have hU : 0 ≤ paper3FluxExpansionPowerCeiling p uStar := by
    exact (paper3FluxExpansionPowerCeiling_pos p heq.u_pos).le
  have hflux : 0 ≤ paper3FluxExpansionL2ConstantGeneralM
      p uStar vStar Csignal := by
    unfold paper3FluxExpansionL2ConstantGeneralM
    dsimp only
    have hCq : 0 ≤ 2 * p.β * Csignal :=
      mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
    have hK0 : 0 ≤
        |paper3SensitivityFactor p.β vStar| * Csignal +
          |paper3SensitivityFactor p.β vStar| * Csignal +
          (2 * p.β * Csignal) * (2 * Csignal) +
          paper3FluxExpansionPowerCeiling p uStar * (2 * p.β * Csignal) *
            (2 * Csignal) := by
      positivity
    positivity
  have hQ : 0 ≤ paper3FluxExpansionFullQuadraticConstantGeneralM
      p uStar vStar Csignal Klog := by
    unfold paper3FluxExpansionFullQuadraticConstantGeneralM
    positivity
  unfold intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
  dsimp only
  exact mul_pos
    (mul_pos (by linarith)
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar)))
    (sq_pos_of_pos (intervalDomainX2SigmaC1Envelope_pos sigma))
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakWindowNonlinearL2ConstantGeneralM_nonneg
    (p : CM2Params) {uStar vStar T : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) (hT : 0 < T) :
    0 ≤ paper3WeakWindowNonlinearL2ConstantGeneralM p uStar vStar T heq := by
  let c := intervalDomainMWeakSupConeFloor uStar
  let M := intervalDomainMWeakSupConeCeiling uStar
  let Cflux := paper3ChemFluxMDerivPositiveTimeConstant p c M T (T / 2)
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let qlin := uStar ^ p.m * paper3SensitivityFactor p.β vStar
  let Kchem := |p.χ₀| * (Cflux + |qlin| * Csignal)
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hM : 0 ≤ M := by
    dsimp [M, intervalDomainMWeakSupConeCeiling]
    linarith [heq.u_pos]
  have hc : 0 < c := by
    simpa [c] using intervalDomainMWeakSupConeFloor_pos heq.u_pos
  have hcM : c ≤ M := by
    simpa [c, M] using
      intervalDomainMWeakSupConeFloor_le_ceiling heq.u_pos
  have hCflux : 0 ≤ Cflux := by
    simpa [Cflux, c, M] using paper3ChemFluxMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT.le (by linarith : 0 < T / 2)
  have hCsignal : 0 ≤ Csignal := by
    simpa [Csignal] using
      (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le
  have hKchem : 0 ≤ Kchem := by
    dsimp [Kchem]
    positivity
  have hKlog : 0 ≤ Klog := by
    simpa [Klog] using
      (paper3UniformLogisticTaylorConstant_pos p heq).le
  unfold paper3WeakWindowNonlinearL2ConstantGeneralM
  dsimp only
  positivity
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every faithful general-`m` weak-window slice has unweighted coefficient
norm controlled by its physical sup distance from equilibrium. -/
theorem weakRestartM_perturbationCoeff_L2_of_solution
    {p : CM2Params} {uStar T delta r H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haTH : D.a + T < H)
    (hdelta : 0 ≤ delta) (hr : r ∈ Set.Icc (0 : ℝ) T) :
    Summable (fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r)) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r))) ≤ 8 * delta := by
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have ht : D.a + r ∈ Set.Ioo (0 : ℝ) H := by
    constructor
    · linarith [D.a_pos, hr.1]
    · exact lt_of_le_of_lt (by linarith [hr.2]) haTH
  have hclose : ∀ x : intervalDomainPoint,
      |u (D.a + r) x - uStar| ≤ 4 * delta := by
    have hmildEq := congrFun D.mild_u r
    have htrajEq := classicalRestartTrajectoryM_eq
      (a := D.a) (h := T) (u := u) hr
    intro x
    have hc := D.close r hr.1 hr.2 x
    rw [hmildEq, htrajEq] at hc
    exact hc
  let phi : ℝ → ℝ := fun x => intervalDomainLift (u (D.a + r)) x - uStar
  have hphiCont : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    dsimp [phi]
    exact ((hsol.regularity.2.2.2.2.1 (D.a + r) ht).1.1.continuousOn).sub
      continuousOn_const
  have hphiMeas : AEStronglyMeasurable phi (intervalMeasure 1) :=
    (BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont).1
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1, |phi x| ≤ 4 * delta := by
    intro x hx
    dsimp [phi]
    rw [show intervalDomainLift (u (D.a + r)) x =
        u (D.a + r) ⟨x, hx⟩ by simp [intervalDomainLift, hx]]
    exact hclose ⟨x, hx⟩
  rcases cosineCoeffs_l2_norm_le_of_pointwise_abs_bound
      (mul_nonneg (by norm_num) hdelta) hphiMeas hpoint with
    ⟨hsum, hnorm⟩
  constructor
  · simpa [intervalDomainPerturbationCosineCoeff, phi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsum
  · unfold coeffL2Norm coeffL2Energy
    have hnorm' := hnorm.trans_eq (by ring : 2 * (4 * delta) = 8 * delta)
    simpa [intervalDomainPerturbationCosineCoeff, phi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm'
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Global-orbit wrapper for the faithful finite-horizon coefficient
estimate. -/
theorem weakRestartM_perturbationCoeff_L2
    {p : CM2Params} {uStar T delta r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hdelta : 0 ≤ delta) (hr : r ∈ Set.Icc (0 : ℝ) T) :
    Summable (fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r)) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r))) ≤ 8 * delta := by
  let H : ℝ := D.a + T + 1
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have hH : 0 < H := by dsimp [H]; linarith [D.a_pos, hT]
  have haTH : D.a + T < H := by dsimp [H]; linarith
  exact weakRestartM_perturbationCoeff_L2_of_solution D
    (hglobal H hH) haTH hdelta hr
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakWindowStrongSmoothingBoundGeneralM_pos
    (p : CM2Params) {uStar vStar T gap rho : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hT : 0 < T) (hgap : 0 < gap) (hrho : 0 < rho)
    (hrho1 : rho < 1) :
    0 < paper3WeakWindowStrongSmoothingBoundGeneralM
      p uStar vStar T gap rho heq := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap rho
  let B := paper3WeakWindowNonlinearL2ConstantGeneralM p uStar vStar T heq
  have hC : 0 ≤ C := by
    simpa [C] using
      (unitIntervalLinearizedStrongSmoothingConstant_pos p hgap hrho).le
  have hB : 0 ≤ B := by
    simpa [B] using
      paper3WeakWindowNonlinearL2ConstantGeneralM_nonneg p heq hT
  have hmass : 0 ≤ restartedKernelMassPositive C rho (gap / 2) := by
    unfold restartedKernelMassPositive
    exact mul_nonneg hC (add_nonneg
      (one_div_nonneg.mpr (by linarith))
      (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ gap / 2) _)
        (Real.Gamma_pos_of_pos (by linarith)).le))
  have hterm1 : 0 ≤ 2 * C * (T / 4) ^ (-rho) :=
    mul_nonneg (mul_nonneg (by norm_num) hC)
      (Real.rpow_nonneg (by linarith : 0 ≤ T / 4) _)
  have hterm2 : 0 ≤ B * restartedKernelMassPositive C rho (gap / 2) :=
    mul_nonneg hB hmass
  unfold paper3WeakWindowStrongSmoothingBoundGeneralM
  dsimp only
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one hterm1) hterm2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Global-orbit wrapper for faithful finite-window strong smoothing. -/
theorem weakRestartM_target_uniform_X2Rho
    {p : CM2Params} {uStar vStar T delta gap rho : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hdelta : 0 ≤ delta) (hdeltaStar : delta ≤ uStar / 16)
    (hdeltaOne : 4 * delta ≤ 1)
    (hrho : 0 < rho) (hrho1 : rho < 1) :
    IntervalDomainX2SigmaPerturbation rho uStar (u T) ∧
      intervalDomainX2SigmaDistance rho uStar (u T) ≤
        paper3WeakWindowStrongSmoothingBoundGeneralM
          p uStar vStar T gap rho heq := by
  let H : ℝ := D.a + T + 1
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have hH : 0 < H := by dsimp [H]; linarith [D.a_pos, hT]
  have haTH : D.a + T < H := by dsimp [H]; linarith
  exact weakRestartM_target_uniform_X2Rho_of_solution
    D heq hgap (hglobal H hH) haTH hdelta hdeltaStar hdeltaOne hrho hrho1
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadiusGeneralM_pos
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    0 < intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K := intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    p sigma uStar vStar heq
  let M := reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  let A := C * K * M
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap hsigma
  have hK : 0 < K := by
    simpa [K] using intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
      p sigma uStar vStar heq
  have hd : 0 < gap / 2 - gap / 4 := by linarith
  have hM : 0 < M := by
    dsimp [M, reservedSingularKernelMass]
    exact mul_pos (Real.rpow_pos_of_pos hd _)
      (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < A := mul_pos (mul_pos hC hK) hM
  unfold intervalDomainStrongBootstrapRadiusGeneralM
  dsimp only
  exact lt_min
    (intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos p sigma heq.u_pos)
    (one_div_pos.mpr (by nlinarith [hA]))
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDeltaGeneralM_pos
    (p : CM2Params) {sigma uStar vStar T gap : ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hT : 0 < T) :
    0 < paper3WeakSupBasinDeltaGeneralM
      p sigma uStar vStar T gap heq := by
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hH : 0 < H := by
    simpa [H] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap.1 hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 hsigma hsigma1
  have hHpow : 0 ≤ H ^ theta := Real.rpow_nonneg hH.le _
  have hratio : 0 < (R / 2) / (1 + H ^ theta) := by positivity
  have hroot : 0 < ((R / 2) / (1 + H ^ theta)) ^ (1 / q) :=
    Real.rpow_pos_of_pos hratio _
  unfold paper3WeakSupBasinDeltaGeneralM
  dsimp only
  exact lt_min (div_pos heq.u_pos (by norm_num))
    (lt_min (by norm_num) (div_pos hroot (by norm_num)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDeltaGeneralM_le_equilibrium
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    paper3WeakSupBasinDeltaGeneralM
        p sigma uStar vStar T gap heq ≤ uStar / 16 :=
  min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDeltaGeneralM_le_quarter
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    paper3WeakSupBasinDeltaGeneralM
        p sigma uStar vStar T gap heq ≤ 1 / 4 :=
  (min_le_right _ _).trans (min_le_left _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful explicit radius makes the interpolation product no larger
than half of the general-`m` strong bootstrap radius. -/
theorem paper3WeakSupBasinDeltaGeneralM_interpolation_bound
    (p : CM2Params) {sigma uStar vStar T gap : ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hT : 0 < T) :
    let rho := (sigma + 1) / 2
    let theta := sigma / rho
    let q := 1 - theta
    let H := paper3WeakWindowStrongSmoothingBoundGeneralM
      p uStar vStar T gap rho heq
    let R := intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq
    (8 * paper3WeakSupBasinDeltaGeneralM
          p sigma uStar vStar T gap heq) ^ q * H ^ theta ≤ R / 2 := by
  dsimp only
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let delta := paper3WeakSupBasinDeltaGeneralM
    p sigma uStar vStar T gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hH : 0 < H := by
    simpa [H] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap.1 hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 hsigma hsigma1
  have hdelta : 0 < delta := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_pos
      p hsigmaStrong hsigma1 heq hgap hT
  let E := H ^ theta
  have hE : 0 ≤ E := Real.rpow_nonneg hH.le _
  let ratio := (R / 2) / (1 + E)
  have hratio : 0 < ratio := by dsimp [ratio]; positivity
  let root := ratio ^ (1 / q)
  have hroot : 0 < root := Real.rpow_pos_of_pos hratio _
  have hdeltaRoot : 8 * delta ≤ root := by
    have hle : delta ≤ root / 8 := by
      dsimp [delta, paper3WeakSupBasinDeltaGeneralM]
      exact (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  have hpow : (8 * delta) ^ q ≤ root ^ q :=
    Real.rpow_le_rpow (mul_nonneg (by norm_num) hdelta.le)
      hdeltaRoot hq.le
  have hrootPow : root ^ q = ratio := by
    dsimp [root]
    rw [← Real.rpow_mul hratio.le]
    have hmul : (1 / q) * q = 1 := by field_simp [hq.ne']
    rw [hmul, Real.rpow_one]
  calc
    (8 * delta) ^ q * H ^ theta = (8 * delta) ^ q * E := by rfl
    _ ≤ root ^ q * E := mul_le_mul_of_nonneg_right hpow hE
    _ = ratio * E := by rw [hrootPow]
    _ ≤ ratio * (1 + E) :=
      mul_le_mul_of_nonneg_left (by linarith) hratio.le
    _ = R / 2 := by
      dsimp [ratio]
      field_simp [show (1 + E) ≠ 0 by positivity]
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) : IntervalDomainMSupToStrongBasinEntry p := by
  intro sigma uStar vStar gap hsigmaStrong hsigma1 heq hgap
  obtain ⟨T, hT, hwindow⟩ :=
    exists_intervalDomainMWeakSupRestartWindow p heq
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let Hbound := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let delta := paper3WeakSupBasinDeltaGeneralM
    p sigma uStar vStar T gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hdelta : 0 < delta := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_pos
      p hsigmaStrong hsigma1 heq hgap hT
  have hdeltaStar : delta ≤ uStar / 16 := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_le_equilibrium
      p sigma uStar vStar T gap heq
  have hdeltaQuarter : delta ≤ 1 / 4 := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_le_quarter
      p sigma uStar vStar T gap heq
  have hdeltaOne : 4 * delta ≤ 1 := by linarith
  have hHbound : 0 < Hbound := by
    simpa [Hbound] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap.1 hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 hsigma hsigma1
  refine ⟨delta, hdelta, T, hT, ?_⟩
  intro u₀ hu₀ hclose u v hglobal htrace
  rcases hwindow delta hdelta hdeltaStar u₀ hu₀ hclose
      u v hglobal htrace with ⟨D⟩
  have hhigh := weakRestartM_target_uniform_X2Rho
    D heq hgap hglobal hdelta.le hdeltaStar hdeltaOne hrho hrho1
  let rtarget := T - D.a
  have htargetMem : rtarget ∈ Set.Icc (0 : ℝ) T := by
    dsimp [rtarget]
    constructor
    · linarith [D.a_le_quarter, hT]
    · linarith [D.a_pos]
  have htarget0Raw := weakRestartM_perturbationCoeff_L2
    D hglobal hdelta.le htargetMem
  have htarget0 :
      Summable (fun n : ℕ =>
        ‖intervalDomainPerturbationCosineCoeff uStar (u T) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ≤
        8 * delta := by
    simpa [rtarget] using htarget0Raw
  have hinterpEnergy := fractionalPowerEnergy_interpolation
    hsigma hsigmaRho htarget0.1 hhigh.1
  have hmem : IntervalDomainX2SigmaPerturbation sigma uStar (u T) := by
    simpa [IntervalDomainX2SigmaPerturbation] using hinterpEnergy.1
  have hinterp := fractionalPowerNorm_interpolation
    hsigma hsigmaRho htarget0.1 hhigh.1
  have hcoeffPow :
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q ≤
        (8 * delta) ^ q :=
    Real.rpow_le_rpow (coeffL2Norm_nonneg _) htarget0.2 hq.le
  have hhighPow :
      intervalDomainX2SigmaDistance rho uStar (u T) ^ theta ≤
        Hbound ^ theta :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (by simpa [Hbound] using hhigh.2)
      htheta.le
  have hproduct :
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q *
          intervalDomainX2SigmaDistance rho uStar (u T) ^ theta ≤
        (8 * delta) ^ q * Hbound ^ theta :=
    mul_le_mul hcoeffPow hhighPow
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) hdelta.le) _)
  have hchosen : (8 * delta) ^ q * Hbound ^ theta ≤ R / 2 := by
    simpa [delta, rho, theta, q, Hbound, R] using
      paper3WeakSupBasinDeltaGeneralM_interpolation_bound
        p hsigmaStrong hsigma1 heq hgap hT
  refine ⟨hmem, ?_⟩
  calc
    intervalDomainX2SigmaDistance sigma uStar (u T) ≤
        coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q *
          intervalDomainX2SigmaDistance rho uStar (u T) ^ theta := by
      simpa [intervalDomainX2SigmaDistance, q, theta] using hinterp
    _ ≤ (8 * delta) ^ q * Hbound ^ theta := hproduct
    _ ≤ R / 2 := hchosen
    _ = intervalDomainStrongBootstrapRadiusGeneralM
        p sigma uStar vStar gap heq / 2 := by rfl
