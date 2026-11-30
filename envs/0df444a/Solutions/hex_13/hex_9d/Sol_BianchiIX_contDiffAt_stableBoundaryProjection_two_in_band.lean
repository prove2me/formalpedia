-- Prove2me | solution 1 for BianchiIX.contDiffAt_stableBoundaryProjection_two_in_band
-- status  : ACCEPTED   (prove)
-- author  : @trppppp
-- created : 2026-11-05T15:26:34.343748+00:00
-- url     : https://prove2.me/submissions/6a73cceb-168f-431e-987f-a0802632429c

import Definitions.hex_f6.hex_70.Def_BianchiIX_Algebra_Flow
import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_42.hex_57.Def_BianchiIX_Algebra_Projective
import Definitions.hex_e4.hex_2c.Def_BianchiIX_Algebra_Coordinates
import Definitions.hex_0d.hex_62.Def_BianchiIX_Dynamics_WallEvolution
import Definitions.hex_44.hex_84.Def_BianchiIX_Dynamics_ProjectiveState
import Definitions.hex_6f.hex_2f.Def_BianchiIX_CompactPhaseExpansionData
import Definitions.hex_30.hex_8e.Def_BianchiIX_Dynamics_MaximalFlow
import Definitions.hex_4a.hex_4d.Def_BianchiIX_Dynamics_ProjectiveClock
import Definitions.hex_e7.hex_1f.Def_BianchiIX_Dynamics_Linearization
import Definitions.hex_69.hex_0f.Def_BianchiIX_Dynamics_ProjectiveOriginalTime
import Definitions.hex_b2.hex_e9.Def_BianchiIX_Dynamics_FlowRegularity
import Definitions.hex_86.hex_d4.Def_BianchiIX_Dynamics_FlowDifferential
import Definitions.hex_c2.hex_b6.Def_BianchiIX_Dynamics_ProjectiveFlowVariation
import Theorems.hex_7e.hex_ba.Thm_BianchiIX_abs_sub_le_integral_bound
import Theorems.hex_fd.hex_ed.Thm_BianchiIX_contDiffAt_fromProjectiveState
import Theorems.hex_83.hex_ae.Thm_BianchiIX_contDiffAt_normalizedMaxCurve_nat
import Theorems.hex_c0.hex_26.Thm_BianchiIX_contDiffAt_projectiveFlowDifferential_one
import Theorems.hex_8c.hex_83.Thm_BianchiIX_contDiffAt_projectiveOriginalField
import Theorems.hex_6e.hex_30.Thm_BianchiIX_contDiffAt_toProjectiveState
import Theorems.hex_51.hex_41.Thm_BianchiIX_fromProjectiveState_clock_pos
import Theorems.hex_84.hex_7b.Thm_BianchiIX_fromProjectiveState_constraint
import Theorems.hex_08.hex_87.Thm_BianchiIX_hasDerivAt_coordinate_variation
import Theorems.hex_b3.hex_f2.Thm_BianchiIX_hasDerivAt_projectiveFlowDifferential_apply
import Theorems.hex_90.hex_a4.Thm_BianchiIX_hasDerivAt_projectiveOriginalFlow
import Theorems.hex_76.hex_1b.Thm_BianchiIX_hasFDerivAt_compact_vector_integral
import Theorems.hex_c7.hex_54.Thm_BianchiIX_hasFDerivAt_stableBoundaryProjection_in_band
import Theorems.hex_85.hex_73.Thm_BianchiIX_hasFDerivAt_stableCenterDifferentialLimit
import Theorems.hex_82.hex_24.Thm_BianchiIX_integral_le_of_exp_decay
import Theorems.hex_24.hex_1d.Thm_BianchiIX_normalizedMaxCurve_regular
import Theorems.hex_56.hex_22.Thm_BianchiIX_normalizedMaxCurve_wall_sign
import Theorems.hex_c2.hex_f6.Thm_BianchiIX_normalizedMaxDomain_contains_Ici_of_constraint
import Theorems.hex_b2.hex_26.Thm_BianchiIX_normalized_constraint_constant
import Theorems.hex_3b.hex_fd.Thm_BianchiIX_normalized_stable_global_region
import Theorems.hex_e8.hex_be.Thm_BianchiIX_projective_chart_differential_inverse
import Theorems.hex_eb.hex_6d.Thm_BianchiIX_stableRescaledSecondDifferential_center_rate
import Theorems.hex_39.hex_0c.Thm_BianchiIX_toProjectiveState_denom_pos
import Theorems.hex_31.hex_fc.Thm_BianchiIX_toProjectiveState_fromProjectiveState
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

section
noncomputable section
open BianchiIX
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem BianchiIX.hasDerivAt_fderiv_apply_const {f : E → F} {gamma : ℝ → E} {v : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (gamma t))
    (hg : HasDerivAt gamma v t) (w : E) :
    HasDerivAt (fun s => fderiv ℝ f (gamma s) w)
      (fderiv ℝ (fderiv ℝ f) (gamma t) v w) t := by
  have H := (hf.hasFDerivAt.comp_hasDerivAt t hg).clm_apply (hasDerivAt_const t w)
  simpa only [Function.comp_apply, ContinuousLinearMap.map_zero, add_zero] using H

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stable_boundary_field (m u w : ℝ) :
    phaseVelocity m u 0 w = m * u ^ 2 - (m + 1) * u * w + w ^ 2 ∧
    strongVelocity m u 0 w = stableStrongRate m u w * u ∧
    activeVelocity m u 0 w = 0 ∧
    weakVelocity m u 0 w = stableWeakRate m u w * w := by
  unfold phaseVelocity strongVelocity activeVelocity weakVelocity coupling
    stableStrongRate stableWeakRate
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

end
end

section
noncomputable section
open BianchiIX
open Set Filter MeasureTheory
open scoped Topology
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem BianchiIX.hasFDerivAt_of_parametric_ode
    {J G : E × ℝ → V} {x : E} {a b : ℝ} {v : V}
    (hab : a ≤ b) (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G (x, t))
    (hJ : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b,
      HasDerivAt (fun r => J (y, r)) (G (y, t)) t)
    (hinit : ∀ᶠ y in 𝓝 x, J (y, a) = v) :
    HasFDerivAt (fun y => J (y, b))
      (∫ t in a..b, (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  have hnear : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G (y, t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (hG t ht).eventually (by norm_num)
  have heq : (fun y => J (y, b)) =ᶠ[𝓝 x] (fun y => v + ∫ t in a..b, G (y, t)) := by
    filter_upwards [hJ, hinit, hnear] with y hy hi hc
    have hcont : ContinuousOn (fun t => G (y, t)) (Icc a b) := fun t ht =>
      ((hc t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hy t (uIcc_of_le hab ▸ ht)) (hcont.intervalIntegrable_of_Icc hab)
    rw [hi] at H
    rw [H, add_sub_cancel]
  have H := (hasFDerivAt_const v x).add (hasFDerivAt_compact_vector_integral hab hG)
  simpa only [zero_add] using H.congr_of_eventuallyEq heq

end
end

section
noncomputable section
open BianchiIX
open Set Filter MeasureTheory
open scoped Topology
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem BianchiIX.hasDerivAt_integral_partial_fderiv {G : E × ℝ → V} {x : E} {a b : ℝ}
    (hab : a ≤ b) (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G (x, t)) :
    HasDerivAt
      (fun s => ∫ t in a..s, (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
      ((fderiv ℝ G (x, b)).comp (ContinuousLinearMap.inl ℝ E ℝ)) b := by
  let S : Set ℝ := {t | ContDiffAt ℝ 1 G (x, t)}
  let D := fun t => (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ContDiffAt ℝ 1 G (x, t) at ht
    exact (continuousAt_const.prodMk (continuousAt_id (x := t))).eventually
      (ht.eventually (by norm_num))
  have hD : ContinuousOn D S := by
    intro t ht
    change ContDiffAt ℝ 1 G (x, t) at ht
    exact (((ht.continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hb : b ∈ S := hG b ⟨hab, le_rfl⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hD.mono (fun t ht => hG t ht)).intervalIntegrable_of_Icc hab)
    (hD.stronglyMeasurableAtFilter hS b hb) (hD.continuousAt (hS.mem_nhds hb))

end
end

section
noncomputable section
open BianchiIX
open Set

private theorem BianchiIX.hasFDerivAt_normalizedMaxCurve_initial {x : NormalizedState} {t₀ t : ℝ}
    (ht : t ∈ normalizedMaxDomain x t₀) :
    HasFDerivAt (fun y => normalizedMaxCurve y t₀ t) (normalizedFlowDifferential x t₀ t) x := by
  have H := (normalizedMaxCurve_regular ht).2.comp x (contDiffAt_id.prodMk contDiffAt_const)
  exact (H.differentiableAt (by norm_num)).hasFDerivAt

end
end

section
noncomputable section
open BianchiIX
open Set Filter Metric
open scoped Topology

private theorem BianchiIX.normalizedFlowDifferential_initial (x : NormalizedState) (t₀ : ℝ) :
    normalizedFlowDifferential x t₀ t₀ = ContinuousLinearMap.id ℝ NormalizedState := by
  simp [normalizedFlowDifferential, normalizedMaxCurve_initial]

end
end

section
noncomputable section
open BianchiIX
open Set Filter Metric
open scoped Topology ContDiff

private theorem BianchiIX.contDiffAt_normalizedMaxCurve_smooth {x : NormalizedState} {t₀ t : ℝ}
    (ht : t ∈ normalizedMaxDomain x t₀) :
    ContDiffAt ℝ ∞ (fun z : NormalizedState × ℝ => normalizedMaxCurve z.1 t₀ z.2) (x, t) :=
  contDiffAt_infty.mpr (fun n => contDiffAt_normalizedMaxCurve_nat n ht)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.normalizedMaxCurve_constraint {x : NormalizedState} {t₀ t : ℝ}
    (ht : t ∈ normalizedMaxDomain x t₀) :
    stateConstraint (normalizedMaxCurve x t₀ t) = stateConstraint x := by
  simpa only [normalizedMaxCurve_initial] using
    normalized_constraint_constant (convex_normalizedMaxDomain x t₀)
      (fun _ hu => hasDerivAt_normalizedMaxCurve hu) (initial_mem_normalizedMaxDomain x t₀) ht

end
end

section
noncomputable section
open BianchiIX
open Set Filter Metric
open scoped Topology

private theorem BianchiIX.contDiffAt_normalizedMaxCurve_two {x : NormalizedState} {t₀ t : ℝ}
    (ht : t ∈ normalizedMaxDomain x t₀) :
    ContDiffAt ℝ 2 (fun z : NormalizedState × ℝ => normalizedMaxCurve z.1 t₀ z.2) (x, t) :=
  (contDiffAt_normalizedMaxCurve_smooth ht).of_le (by decide)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.projectiveFlowDifferential_initial {y : ProjectiveState} (hD : 0 < projectiveStateDenom y) (t₀ : ℝ) :
    projectiveFlowDifferential y t₀ t₀ = ContinuousLinearMap.id ℝ ProjectiveState := by
  rw [projectiveFlowDifferential, normalizedMaxCurve_initial, normalizedFlowDifferential_initial,
    ContinuousLinearMap.id_comp, projective_chart_differential_inverse hD]

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.hasFDerivAt_projectiveOriginalFlow_initial {y : ProjectiveState} {t₀ t : ℝ}
    (hD : 0 < projectiveStateDenom y) (ht : t ∈ normalizedMaxDomain (fromProjectiveState y) t₀)
    (hA : 0 < 1 + normalizedMaxCurve (fromProjectiveState y) t₀ t 0) :
    HasFDerivAt (fun z => projectiveOriginalFlow z t₀ t) (projectiveFlowDifferential y t₀ t) y := by
  have hfrom := ((contDiffAt_fromProjectiveState 1 (ne_of_gt hD)).differentiableAt (by norm_num)).hasFDerivAt
  have hto := ((contDiffAt_toProjectiveState 1 (ne_of_gt hA)).differentiableAt (by norm_num)).hasFDerivAt
  exact hto.comp y ((hasFDerivAt_normalizedMaxCurve_initial ht).comp y hfrom)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.hasDerivAt_projectiveOriginalFlow_time {y : ProjectiveState} {t₀ t : ℝ}
    (hD : 0 < projectiveStateDenom y) (ht : t ∈ normalizedMaxDomain (fromProjectiveState y) t₀)
    (hA : 0 < 1 + normalizedMaxCurve (fromProjectiveState y) t₀ t 0) :
    HasDerivAt (projectiveOriginalFlow y t₀)
      (projectiveOriginalField (projectiveOriginalFlow y t₀ t)) t := by
  have hc : stateConstraint (normalizedMaxCurve (fromProjectiveState y) t₀ t) = 1 :=
    (normalizedMaxCurve_constraint ht).trans (fromProjectiveState_constraint (ne_of_gt hD))
  exact hasDerivAt_projectiveOriginalFlow (hasDerivAt_normalizedMaxCurve ht) (ne_of_gt hA) hc

end
end

section
noncomputable section
open BianchiIX
open Set

private theorem BianchiIX.contDiffAt_projectiveOriginalFlow_two {y : ProjectiveState} {t₀ t : ℝ}
    (hD : 0 < projectiveStateDenom y) (ht : t ∈ normalizedMaxDomain (fromProjectiveState y) t₀)
    (hA : 0 < 1 + normalizedMaxCurve (fromProjectiveState y) t₀ t 0) :
    ContDiffAt ℝ 2 (fun z : ProjectiveState × ℝ => projectiveOriginalFlow z.1 t₀ z.2) (y, t) := by
  have hparam : ContDiffAt ℝ 2 (fun z : ProjectiveState × ℝ => (fromProjectiveState z.1, z.2)) (y, t) :=
    ((contDiffAt_fromProjectiveState 2 (ne_of_gt hD)).comp (y, t) contDiffAt_fst).prodMk contDiffAt_snd
  have hN : ContDiffAt ℝ 2 (fun z : ProjectiveState × ℝ => normalizedMaxCurve (fromProjectiveState z.1) t₀ z.2) (y, t) := by
    simpa only [Function.comp_def] using (contDiffAt_normalizedMaxCurve_two ht).comp (y, t) hparam
  simpa only [Function.comp_def, projectiveOriginalFlow] using
    (contDiffAt_toProjectiveState 2 (ne_of_gt hA)).comp (y, t) hN

end
end

section
noncomputable section
open BianchiIX
open Set Filter MeasureTheory
open scoped Topology

private theorem BianchiIX.stableBoundaryEntry_denom_pos (m u w : ℝ) :
    0 < projectiveStateDenom (stableBoundaryEntry m u w) := by
  change 0 < projectiveDenom m u 0 w
  have H : projectiveDenom m u 0 w = 3 + m ^ 2 + (u - w) ^ 2 := by
    unfold projectiveDenom curvature
    ring
  rw [H]
  positivity

end
end

section
noncomputable section
open BianchiIX
open Set Filter MeasureTheory
open scoped Topology

private theorem BianchiIX.stableBoundaryOrbit_initial (m u w : ℝ) :
    stableBoundaryOrbit m u w 0 = stableBoundaryEntry m u w := by
  unfold stableBoundaryOrbit
  rw [normalizedMaxCurve_initial]
  exact toProjectiveState_fromProjectiveState (ne_of_gt (stableBoundaryEntry_denom_pos m u w))

end
end

section
noncomputable section
open BianchiIX
open Set Filter MeasureTheory
open scoped Topology

private theorem BianchiIX.stableBoundaryOrbit_global {m c u w : ℝ}
    (hc : 2 ≤ c) (hm : |m - c| ≤ 1 / 40)
    (hu : |u| ≤ 1 / 200) (hw : |w| ≤ 1 / 200) :
    ∀ t ≥ 0,
      3 / (c + 1) ^ 2 ≤ normalizedProjectiveRate (fromProjectiveState (stableBoundaryEntry m u w)) 0 t ∧
      stableBoundaryRegion c (stableBoundaryOrbit m u w t) ∧
      |stableBoundaryOrbit m u w t 0 - m| ≤ 8 * (|u| + |w|) ^ 2 / (c + 1) ∧
      |stableBoundaryOrbit m u w t 1| ≤ |u| ∧ |stableBoundaryOrbit m u w t 3| ≤ |w| := by
  have hD := stableBoundaryEntry_denom_pos m u w
  have hx := fromProjectiveState_constraint (ne_of_gt hD)
  have hA : 0 < normalizedProjectiveRate (fromProjectiveState (stableBoundaryEntry m u w)) 0 0 := by
    unfold normalizedProjectiveRate
    rw [normalizedMaxCurve_initial]
    exact fromProjectiveState_clock_pos hD
  have hi := stableBoundaryOrbit_initial m u w
  have H := normalized_stable_global_region hx hc (le_refl 0) hA
  change |stableBoundaryOrbit m u w 0 0 - c| ≤ 1 / 40 →
    |stableBoundaryOrbit m u w 0 1| ≤ 1 / 200 → stableBoundaryOrbit m u w 0 2 = 0 →
    |stableBoundaryOrbit m u w 0 3| ≤ 1 / 200 → _ at H
  have H' := H (by simpa [hi, stableBoundaryEntry] using hm)
    (by simpa [hi, stableBoundaryEntry] using hu) (by simp [hi, stableBoundaryEntry])
    (by simpa [hi, stableBoundaryEntry] using hw)
  change ∀ t ≥ 0, _ ∧ stableBoundaryRegion c (stableBoundaryOrbit m u w t) ∧
    |stableBoundaryOrbit m u w t 0 - stableBoundaryOrbit m u w 0 0| ≤
      8 * (|stableBoundaryOrbit m u w 0 1| + |stableBoundaryOrbit m u w 0 3|) ^ 2 / (c + 1) ∧
    |stableBoundaryOrbit m u w t 1| ≤ |stableBoundaryOrbit m u w 0 1| ∧
    |stableBoundaryOrbit m u w t 3| ≤ |stableBoundaryOrbit m u w 0 3| at H'
  simpa [hi, stableBoundaryEntry] using H'

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.contDiffAt_stableBoundaryOrbit_two {y : Fin 3 → ℝ} {c t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (ht : 0 ≤ t) :
    ContDiffAt ℝ 2 (fun z : (Fin 3 → ℝ) × ℝ => stableBoundaryOrbit (z.1 0) (z.1 1) (z.1 2) z.2) (y, t) := by
  have hD := stableBoundaryEntry_denom_pos (y 0) (y 1) (y 2)
  have hx := fromProjectiveState_constraint (ne_of_gt hD)
  have hdom := normalizedMaxDomain_contains_Ici_of_constraint hx 0 ht
  have hK : 0 < c + 1 := by linarith
  have hA := lt_of_lt_of_le (by positivity : 0 < 3 / (c + 1) ^ 2)
    (stableBoundaryOrbit_global hc hm hu hw t ht).1
  have hentry : ContDiffAt ℝ 2
      (fun z : (Fin 3 → ℝ) × ℝ => (stableBoundaryEntry (z.1 0) (z.1 1) (z.1 2), z.2)) (y, t) := by
    apply ContDiffAt.prodMk _ contDiffAt_snd
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [stableBoundaryEntry] <;> fun_prop
  have H := (contDiffAt_projectiveOriginalFlow_two hD hdom hA).comp (y, t) hentry
  exact H

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableInclusion_apply (y : StableState) : stableInclusion y = ![y 0, y 1, 0, y 2] := by
  ext i
  fin_cases i <;> rfl

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableInclusion_entry (y : StableState) :
    stableInclusion y = stableBoundaryEntry (y 0) (y 1) (y 2) := stableInclusion_apply y

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableRestriction_inclusion (y : StableState) : stableRestriction (stableInclusion y) = y := by
  ext i
  fin_cases i <;> rfl

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableInclusion_restriction {y : ProjectiveState} (hy : y 2 = 0) :
    stableInclusion (stableRestriction y) = y := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact hy.symm
  · rfl

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableBoundaryDenom_pos (y : StableState) : 0 < stableBoundaryDenom y := by
  unfold stableBoundaryDenom
  positivity

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableBoundaryDenom_eq (y : StableState) :
    projectiveStateDenom (stableInclusion y) = stableBoundaryDenom y := by
  change projectiveDenom (y 0) (y 1) 0 (y 2) = _
  unfold projectiveDenom curvature stableBoundaryDenom
  ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableBoundaryField_inclusion (y : StableState) :
    projectiveField (stableInclusion y) = stableInclusion (stableBoundaryField y) := by
  obtain ⟨hM, hU, hV, hW⟩ := stable_boundary_field (y 0) (y 1) (y 2)
  ext i
  fin_cases i
  · exact hM
  · exact hU
  · exact hV
  · exact hW

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableOriginalField_inclusion (y : StableState) :
    projectiveOriginalField (stableInclusion y) = stableInclusion (stableOriginalField y) := by
  rw [projectiveOriginalField, stableBoundaryDenom_eq, stableBoundaryField_inclusion,
    stableOriginalField, map_smul]

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableOriginalField_restriction {y : ProjectiveState} (hy : y 2 = 0) :
    stableRestriction (projectiveOriginalField y) = stableOriginalField (stableRestriction y) := by
  rw [← stableInclusion_restriction hy, stableOriginalField_inclusion, stableRestriction_inclusion,
    stableRestriction_inclusion]

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.contDiff_stableBoundaryField (n : WithTop ℕ∞) : ContDiff ℝ n stableBoundaryField := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [stableBoundaryField, stableStrongRate, stableWeakRate] <;> fun_prop

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.contDiff_stableBoundaryDenom (n : WithTop ℕ∞) : ContDiff ℝ n stableBoundaryDenom := by
  unfold stableBoundaryDenom
  fun_prop

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.contDiff_stableOriginalField (n : WithTop ℕ∞) : ContDiff ℝ n stableOriginalField := by
  apply (contDiff_const.div (contDiff_stableBoundaryDenom n)
    (fun y => ne_of_gt (stableBoundaryDenom_pos y))).smul (contDiff_stableBoundaryField n)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableBoundaryOrbit_active_zero (m u w : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stableBoundaryOrbit m u w t 2 = 0 := by
  let x := fromProjectiveState (stableBoundaryEntry m u w)
  have hx : stateConstraint x = 1 := fromProjectiveState_constraint (ne_of_gt (stableBoundaryEntry_denom_pos m u w))
  have hzero : wallValue 1 x = 0 := by
    simp [x, wallValue, fromProjectiveState, stableBoundaryEntry]
  have H := (normalizedMaxCurve_wall_sign hx ht 1).1.mpr hzero
  change normalizedMaxCurve x 0 t 3 = 0 at H
  change Real.sqrt 3 * normalizedMaxCurve x 0 t 3 / (1 + normalizedMaxCurve x 0 t 0) = 0
  rw [H, mul_zero, zero_div]

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableOriginalFlow_eq (y : StableState) (t : ℝ) :
    stableOriginalFlow y t = stableRestriction (stableBoundaryOrbit (y 0) (y 1) (y 2) t) := by
  simp only [stableOriginalFlow, stableInclusion_entry, projectiveOriginalFlow, stableBoundaryOrbit]

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableProjectiveFlow_active_zero (y : StableState) {t : ℝ} (ht : 0 ≤ t) :
    projectiveOriginalFlow (stableInclusion y) 0 t 2 = 0 := by
  simpa only [stableInclusion_entry, projectiveOriginalFlow, stableBoundaryOrbit] using
    stableBoundaryOrbit_active_zero (y 0) (y 1) (y 2) ht

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableProjectiveFlow_rate_pos {y : StableState} {c t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (ht : 0 ≤ t) :
    0 < normalizedProjectiveRate (fromProjectiveState (stableInclusion y)) 0 t := by
  have hK : 0 < c + 1 := by linarith
  rw [stableInclusion_entry]
  exact lt_of_lt_of_le (by positivity : 0 < 3 / (c + 1) ^ 2)
    (stableBoundaryOrbit_global hc hm hu hw t ht).1

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableFlowDifferential_initial (y : StableState) :
    stableFlowDifferential y 0 = ContinuousLinearMap.id ℝ StableState := by
  rw [stableFlowDifferential, projectiveFlowDifferential_initial
    (by rw [stableBoundaryDenom_eq]; exact stableBoundaryDenom_pos y), ContinuousLinearMap.id_comp]
  ext v i
  exact congrFun (stableRestriction_inclusion v) i

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.hasFDerivAt_stableOriginalFlow {y : StableState} {c t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (ht : 0 ≤ t) :
    HasFDerivAt (fun z => stableOriginalFlow z t) (stableFlowDifferential y t) y := by
  have hD : 0 < projectiveStateDenom (stableInclusion y) := by
    rw [stableBoundaryDenom_eq]
    exact stableBoundaryDenom_pos y
  have hx := fromProjectiveState_constraint (ne_of_gt hD)
  have hdom := normalizedMaxDomain_contains_Ici_of_constraint hx 0 ht
  have hA := stableProjectiveFlow_rate_pos hc hm hu hw ht
  have H := stableRestriction.hasFDerivAt.comp y
    ((hasFDerivAt_projectiveOriginalFlow_initial hD hdom hA).comp y stableInclusion.hasFDerivAt)
  exact H

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.hasDerivAt_stableFlowDifferential_apply {y : StableState} {c t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (ht : 0 ≤ t) (v : StableState) :
    HasDerivAt (fun s => stableFlowDifferential y s v)
      (fderiv ℝ stableOriginalField (stableOriginalFlow y t) (stableFlowDifferential y t v)) t := by
  let alpha := projectiveOriginalFlow (stableInclusion y) 0
  let V := fun s => projectiveFlowDifferential (stableInclusion y) 0 s (stableInclusion v)
  let b := fun z : StableState => projectiveOriginalFlow (stableInclusion z) 0 t
  have hD : 0 < projectiveStateDenom (stableInclusion y) := by
    rw [stableBoundaryDenom_eq]
    exact stableBoundaryDenom_pos y
  have hx := fromProjectiveState_constraint (ne_of_gt hD)
  have hdom := normalizedMaxDomain_contains_Ici_of_constraint hx 0 ht
  have hA := stableProjectiveFlow_rate_pos hc hm hu hw ht
  have hb := (hasFDerivAt_projectiveOriginalFlow_initial hD hdom hA).comp y stableInclusion.hasFDerivAt
  have halpha := hasDerivAt_projectiveOriginalFlow_time hD hdom hA
  have hV := hasDerivAt_projectiveFlowDifferential_apply hD hdom hA (stableInclusion v)
  have hDout : 0 < projectiveStateDenom (alpha t) := by
    have hcon := (normalizedMaxCurve_constraint hdom).trans (fromProjectiveState_constraint (ne_of_gt hD))
    exact toProjectiveState_denom_pos hA hcon
  have heq : (fun z => fderiv ℝ stableRestriction (b z) (projectiveOriginalField (b z))) =ᶠ[𝓝 y]
      (fun z => stableOriginalField (stableRestriction (b z))) := by
    apply Eventually.of_forall
    intro z
    simp only [stableRestriction.fderiv]
    exact stableOriginalField_restriction (stableProjectiveFlow_active_zero z ht)
  have H := hasDerivAt_coordinate_variation stableRestriction.contDiff.contDiffAt
    ((contDiffAt_projectiveOriginalField 1 hDout.ne').differentiableAt (by norm_num))
    ((contDiff_stableOriginalField 1).differentiable (by norm_num) (stableRestriction (alpha t)))
    halpha hV hb rfl rfl heq
  simpa only [stableRestriction.fderiv, stableFlowDifferential, stableOriginalFlow, alpha,
    ContinuousLinearMap.comp_apply] using H

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.hasDerivAt_stableBoundaryField {gamma : ℝ → StableState} {v : StableState} {t : ℝ}
    (h : HasDerivAt gamma v t) :
    HasDerivAt (fun s => stableBoundaryField (gamma s))
      ((stableBoundaryJacobian (gamma t)).mulVec v) t := by
  have hm := hasDerivAt_pi.mp h 0
  have hu := hasDerivAt_pi.mp h 1
  have hw := hasDerivAt_pi.mp h 2
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (((hm.mul (hu.pow 2)).sub (((hm.add_const 1).mul hu).mul hw)).add
      (hw.pow 2)).congr_deriv
    simp [stableBoundaryJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · apply ((((((hasDerivAt_const t (1 : ℝ)).sub (hm.pow 2)).sub
      (hw.pow 2)).add (hu.pow 2)).div_const 2).mul hu).congr_deriv
    simp [stableBoundaryJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · apply ((((hm.add_const 1).add (hu.mul hw)).sub (hu.pow 2)).neg.mul hw).congr_deriv
    simp [stableBoundaryJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.hasDerivAt_stableBoundaryDenom {gamma : ℝ → StableState} {v : StableState} {t : ℝ}
    (h : HasDerivAt gamma v t) :
    HasDerivAt (fun s => stableBoundaryDenom (gamma s))
      (dotProduct (stableDenomGradient (gamma t)) v) t := by
  have hm := hasDerivAt_pi.mp h 0
  have hu := hasDerivAt_pi.mp h 1
  have hw := hasDerivAt_pi.mp h 2
  apply (((hm.pow 2).const_add 3).add ((hu.sub hw).pow 2)).congr_deriv
  simp [stableDenomGradient, dotProduct, Fin.sum_univ_succ]
  ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.hasDerivAt_stableOriginalField {gamma : ℝ → StableState} {v : StableState} {t : ℝ}
    (h : HasDerivAt gamma v t) :
    HasDerivAt (fun s => stableOriginalField (gamma s))
      ((stableOriginalJacobian (gamma t)).mulVec v) t := by
  have hd := hasDerivAt_stableBoundaryDenom h
  have hf := hasDerivAt_stableBoundaryField h
  apply (((hasDerivAt_const t (6 : ℝ)).div hd
    (stableBoundaryDenom_pos (gamma t)).ne').smul hf).congr_deriv
  ext i
  simp [stableOriginalJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableOriginalField_fderiv (y v : StableState) :
    fderiv ℝ stableOriginalField y v = (stableOriginalJacobian y).mulVec v := by
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    convert! (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
    simp
  have hf := ((contDiff_stableOriginalField 1).differentiable (by norm_num) y).hasFDerivAt
  have hzero : y + (0 : ℝ) • v = y := by simp
  have H := (hzero.symm ▸ hf).comp_hasDerivAt 0 hl
  simpa only [hzero] using H.unique (hasDerivAt_stableOriginalField hl)

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableFlow_variational_equation {y : StableState} {c t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (ht : 0 ≤ t) (v : StableState) :
    HasDerivAt (fun s => stableFlowDifferential y s v)
      ((stableOriginalJacobian (stableOriginalFlow y t)).mulVec (stableFlowDifferential y t v)) t := by
  simpa only [stableOriginalField_fderiv] using
    hasDerivAt_stableFlowDifferential_apply hc hm hu hw ht v

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableBoundaryJacobian_mulVec (y v : StableState) :
    (stableBoundaryJacobian y).mulVec v =
      ![(y 1 ^ 2 - y 1 * y 2) * v 0 + (2 * y 0 * y 1 - (y 0 + 1) * y 2) * v 1 +
          (-(y 0 + 1) * y 1 + 2 * y 2) * v 2,
        (-y 0 * y 1) * v 0 + ((1 - y 0 ^ 2 - y 2 ^ 2 + 3 * y 1 ^ 2) / 2) * v 1 +
          (-y 1 * y 2) * v 2,
        -y 2 * v 0 + (2 * y 1 - y 2) * y 2 * v 1 -
          (y 0 + 1 + 2 * y 1 * y 2 - y 1 ^ 2) * v 2] := by
  ext i
  fin_cases i <;> simp [stableBoundaryJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableDenomGradient_dotProduct (y v : StableState) :
    dotProduct (stableDenomGradient y) v =
      2 * y 0 * v 0 + 2 * (y 1 - y 2) * (v 1 - v 2) := by
  simp [stableDenomGradient, dotProduct, Fin.sum_univ_succ]
  ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.hasDerivAt_stableBoundaryJacobian_mulVec
    {gamma : ℝ → StableState} {v : StableState} {t : ℝ}
    (h : HasDerivAt gamma v t) (w : StableState) :
    HasDerivAt (fun s => (stableBoundaryJacobian (gamma s)).mulVec w)
      (stableBoundaryHessian (gamma t) v w) t := by
  simp only [stableBoundaryJacobian_mulVec]
  have hm := hasDerivAt_pi.mp h 0
  have hu := hasDerivAt_pi.mp h 1
  have hw := hasDerivAt_pi.mp h 2
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply ((((hu.pow 2).sub (hu.mul hw)).mul_const (w 0)).add
      ((((hm.const_mul 2).mul hu).sub ((hm.add_const 1).mul hw)).mul_const (w 1)) |>.add
      ((((hm.add_const 1).neg.mul hu).add (hw.const_mul 2)).mul_const (w 2))).congr_deriv
    dsimp [stableBoundaryHessian]
    ring
  · apply (((hm.neg.mul hu).mul_const (w 0)).add
      ((((((hasDerivAt_const t (1 : ℝ)).sub (hm.pow 2)).sub (hw.pow 2)).add
        ((hu.pow 2).const_mul 3)).div_const 2).mul_const (w 1)) |>.add
      ((hu.neg.mul hw).mul_const (w 2))).congr_deriv
    dsimp [stableBoundaryHessian]
    ring
  · apply (((hw.neg.mul_const (w 0)).add
      ((((hu.const_mul 2).sub hw).mul hw).mul_const (w 1))).sub
      ((((hm.add_const 1).add (((hu.const_mul 2).mul hw))).sub (hu.pow 2)).mul_const (w 2))).congr_deriv
    dsimp [stableBoundaryHessian]
    ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.hasDerivAt_stableDenomGradient_dotProduct
    {gamma : ℝ → StableState} {v : StableState} {t : ℝ}
    (h : HasDerivAt gamma v t) (w : StableState) :
    HasDerivAt (fun s => dotProduct (stableDenomGradient (gamma s)) w)
      (stableDenomHessian v w) t := by
  simp only [stableDenomGradient_dotProduct]
  have hm := hasDerivAt_pi.mp h 0
  have hu := hasDerivAt_pi.mp h 1
  have hw := hasDerivAt_pi.mp h 2
  exact ((hm.const_mul 2).mul_const (w 0)).add
    (((hu.sub hw).const_mul 2).mul_const (w 1 - w 2))

end
end

section
noncomputable section
open BianchiIX
open Filter
open scoped Topology

private theorem BianchiIX.stableRescaledDifferential_initial (K : ℝ) (y : StableState) :
    stableRescaledDifferential K y 0 = ContinuousLinearMap.id ℝ StableState := by
  simp only [stableRescaledDifferential, mul_zero, stableFlowDifferential_initial]

end
end

section
noncomputable section
open BianchiIX
open Filter
open scoped Topology

private theorem BianchiIX.hasFDerivAt_stableRescaledFlow {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) :
    HasFDerivAt (fun z => stableRescaledFlow K z s) (stableRescaledDifferential K y s) y :=
  hasFDerivAt_stableOriginalFlow hc hm hu hw (mul_nonneg hK.le hs)

end
end

section
noncomputable section
open BianchiIX
open Filter
open scoped Topology

private theorem BianchiIX.stableRescaledFlow_variational_equation {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) (v : StableState) :
    HasDerivAt (fun r => stableRescaledDifferential K y r v)
      (K • (stableOriginalJacobian (stableRescaledFlow K y s)).mulVec
        (stableRescaledDifferential K y s v)) s := by
  exact (stableFlow_variational_equation hc hm hu hw (mul_nonneg hK.le hs) v).scomp s
    (by simpa using (hasDerivAt_id s).const_mul K)

end
end

section
noncomputable section
open BianchiIX
open Filter
open scoped Topology

private theorem BianchiIX.contDiffAt_stableOriginalFlow_two {y : StableState} {c t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (ht : 0 ≤ t) :
    ContDiffAt ℝ 2 (fun z : StableState × ℝ => stableOriginalFlow z.1 z.2) (y, t) := by
  simp_rw [stableOriginalFlow_eq]
  exact stableRestriction.contDiff.contDiffAt.comp (y, t)
    (contDiffAt_stableBoundaryOrbit_two hc hm hu hw ht)

end
end

section
noncomputable section
open BianchiIX
open Filter
open scoped Topology

private theorem BianchiIX.contDiffAt_stableRescaledFlow_two {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun z : StableState × ℝ => stableRescaledFlow K z.1 z.2) (y, s) := by
  have H := contDiffAt_stableOriginalFlow_two hc hm hu hw (mul_nonneg hK.le hs)
  have hmap : ContDiffAt ℝ 2 (fun z : StableState × ℝ => (z.1, K * z.2)) (y, s) :=
    contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have H' := H.comp (y, s) hmap
  exact H'

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableOriginalJacobian_mulVec (y v : StableState) :
    (stableOriginalJacobian y).mulVec v =
      (6 / stableBoundaryDenom y) • (stableBoundaryJacobian y).mulVec v -
        (6 * dotProduct (stableDenomGradient y) v / stableBoundaryDenom y ^ 2) •
          stableBoundaryField y := by
  ext i
  simp [stableOriginalJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.hasDerivAt_stableOriginalJacobian_mulVec
    {gamma : ℝ → StableState} {v : StableState} {t : ℝ}
    (h : HasDerivAt gamma v t) (w : StableState) :
    HasDerivAt (fun s => (stableOriginalJacobian (gamma s)).mulVec w)
      (stableOriginalHessian (gamma t) v w) t := by
  simp only [stableOriginalJacobian_mulVec]
  have hD := hasDerivAt_stableBoundaryDenom h
  have hg := hasDerivAt_stableDenomGradient_dotProduct h w
  have hJ := hasDerivAt_stableBoundaryJacobian_mulVec h w
  have hf := hasDerivAt_stableBoundaryField h
  have hpos := stableBoundaryDenom_pos (gamma t)
  apply ((((hasDerivAt_const t (6 : ℝ)).div hD hpos.ne').smul hJ).sub
    (((hg.const_mul 6).div (hD.pow 2) (pow_ne_zero 2 hpos.ne')).smul hf)).congr_deriv
  ext i
  dsimp [stableOriginalHessian]
  field_simp
  ring

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableOriginalField_fderiv2 (y v w : StableState) :
    fderiv ℝ (fderiv ℝ stableOriginalField) y v w = stableOriginalHessian y v w := by
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    convert! (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
    simp
  have hD : Differentiable ℝ (fderiv ℝ stableOriginalField) :=
    ((contDiff_stableOriginalField 2).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have H := hasDerivAt_fderiv_apply_const (hD (y + (0 : ℝ) • v)) hl w
  simp only [stableOriginalField_fderiv] at H
  simpa only [zero_smul, add_zero] using H.unique (hasDerivAt_stableOriginalJacobian_mulVec hl w)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.contDiffAt_stableRescaledDifferential_one {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) :
    ContDiffAt ℝ 1 (fun z : StableState × ℝ => stableRescaledDifferential K z.1 z.2) (y, s) := by
  have hD : 0 < projectiveStateDenom (stableInclusion y) := by
    rw [stableBoundaryDenom_eq]
    exact stableBoundaryDenom_pos y
  have ht := mul_nonneg hK.le hs
  have hdom := normalizedMaxDomain_contains_Ici_of_constraint
    (fromProjectiveState_constraint hD.ne') 0 ht
  have hA := stableProjectiveFlow_rate_pos hc hm hu hw ht
  have hp : ContDiffAt ℝ 1
      (fun z : StableState × ℝ => (stableInclusion z.1, K * z.2)) (y, s) :=
    (stableInclusion.contDiff.contDiffAt.comp (y, s) contDiffAt_fst).prodMk
      (contDiffAt_const.mul contDiffAt_snd)
  have H := (contDiffAt_projectiveFlowDifferential_one hD hdom hA).comp (y, s) hp
  exact contDiffAt_const.clm_comp (H.clm_comp contDiffAt_const)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.hasFDerivAt_stableRescaledDifferential {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) :
    HasFDerivAt (fun z => stableRescaledDifferential K z s)
      (stableRescaledSecondDifferential K y s) y := by
  have H := ((contDiffAt_stableRescaledDifferential_one hK hc hm hu hw hs).differentiableAt
    (by norm_num)).hasFDerivAt
  exact H.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.continuousAt_stableRescaledSecondDifferential {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) :
    ContinuousAt (fun z : StableState × ℝ => stableRescaledSecondDifferential K z.1 z.2) (y, s) :=
  ((contDiffAt_stableRescaledDifferential_one hK hc hm hu hw hs).continuousAt_fderiv
    (by norm_num)).clm_comp continuousAt_const

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.contDiffAt_stableRescaledVariationRate_one {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) (w : StableState) :
    ContDiffAt ℝ 1 (stableRescaledVariationRate K w) (y, s) := by
  have hF := (contDiffAt_stableRescaledFlow_two hK hc hm hu hw hs).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hD := ((contDiff_stableOriginalField 2).fderiv_right
    (m := 1) (by norm_num)).contDiffAt.comp (y, s) hF
  have hJ := (contDiffAt_stableRescaledDifferential_one hK hc hm hu hw hs).clm_apply
    (contDiffAt_const (c := w))
  exact (contDiffAt_const (c := K)).smul (hD.clm_apply hJ)

end
end

section
noncomputable section
open BianchiIX

private theorem BianchiIX.stableRescaledVariationRate_fderiv_initial {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) (v w : StableState) :
    fderiv ℝ (stableRescaledVariationRate K w) (y, s) (v, 0) =
      stableRescaledSecondSource K v w (y, s) := by
  have hF := hasFDerivAt_stableRescaledFlow hK hc hm hu hw hs
  have hJ := (hasFDerivAt_stableRescaledDifferential hK hc hm hu hw hs).clm_apply
    (hasFDerivAt_const w y)
  have hD := (((contDiff_stableOriginalField 2).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
      (stableRescaledFlow K y s)).hasFDerivAt.comp y hF
  have H := (hD.clm_apply hJ).const_smul K
  have hpartial := ((contDiffAt_stableRescaledVariationRate_one hK hc hm hu hw hs w).differentiableAt
    (by norm_num)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)
  have Heq := congrArg (fun L : StableState →L[ℝ] StableState => L v) (hpartial.unique H)
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, stableOriginalField_fderiv2,
    stableOriginalField_fderiv, stableRescaledSecondSource, add_comm] using Heq

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.isOpen_stableParameterDomain (c : ℝ) : IsOpen (stableParameterDomain c) :=
  (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
    ((isOpen_lt (continuous_apply 1).abs continuous_const).inter
      (isOpen_lt (continuous_apply 2).abs continuous_const))

end
end

section
noncomputable section
open BianchiIX
open Set Filter MeasureTheory
open scoped Topology

private theorem BianchiIX.stableRescaledSecondDifferential_eq_integral {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| < 1 / 40)
    (hu : |y 1| < 1 / 200) (hw : |y 2| < 1 / 200) (hs : 0 ≤ s) (v w : StableState) :
    stableRescaledSecondDifferential K y s v w = stableSecondIntegral K y w s v := by
  have hG (r : ℝ) (hr : r ∈ Icc 0 s) :
      ContDiffAt ℝ 1 (stableRescaledVariationRate K w) (y, r) :=
    contDiffAt_stableRescaledVariationRate_one hK hc hm.le hu.le hw.le hr.1 w
  have hJ : ∀ᶠ z in 𝓝 y, ∀ r ∈ Icc 0 s,
      HasDerivAt (fun a => stableRescaledDifferential K z a w)
        (stableRescaledVariationRate K w (z, r)) r := by
    filter_upwards [(isOpen_stableParameterDomain c).mem_nhds ⟨hm, hu, hw⟩] with z hz
    intro r hr
    simpa only [stableRescaledVariationRate, stableOriginalField_fderiv] using
      stableRescaledFlow_variational_equation hK hc hz.1.le hz.2.1.le hz.2.2.le hr.1 w
  have hi : ∀ᶠ z in 𝓝 y, stableRescaledDifferential K z 0 w = w := by
    filter_upwards [] with z
    simp only [stableRescaledDifferential_initial, ContinuousLinearMap.id_apply]
  have H := hasFDerivAt_of_parametric_ode
    (J := fun p : StableState × ℝ => stableRescaledDifferential K p.1 p.2 w)
    (v := w) hs hG hJ hi
  have hactual := (hasFDerivAt_stableRescaledDifferential hK hc hm.le hu.le hw.le hs).clm_apply
    (hasFDerivAt_const w y)
  have Heq := congrArg (fun L : StableState →L[ℝ] StableState => L v) (hactual.unique H)
  simpa only [ContinuousLinearMap.comp_apply, add_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply, stableSecondIntegral] using Heq

end
end

section
noncomputable section
open BianchiIX
open Set Filter MeasureTheory
open scoped Topology

private theorem BianchiIX.hasDerivAt_stableSecondIntegral_apply {K : ℝ} {y : StableState} {c s : ℝ}
    (hK : 0 < K) (hc : 2 ≤ c) (hm : |y 0 - c| ≤ 1 / 40)
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) (hs : 0 ≤ s) (v w : StableState) :
    HasDerivAt (fun r => stableSecondIntegral K y w r v)
      (stableRescaledSecondSource K v w (y, s)) s := by
  have H := hasDerivAt_integral_partial_fderiv hs
    (fun r hr => contDiffAt_stableRescaledVariationRate_one hK hc hm hu hw hr.1 w)
  have Hv := H.clm_apply (hasDerivAt_const s v)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, map_zero, add_zero,
    stableRescaledVariationRate_fderiv_initial hK hc hm hu hw hs v w, stableSecondIntegral] using Hv

end
end

section
noncomputable section
open BianchiIX
open Set

private theorem BianchiIX.stableSecondCenterBudget_nonneg (y : StableState) : 0 ≤ stableSecondCenterBudget y := by
  unfold stableSecondCenterBudget
  positivity

end
end

section
noncomputable section
open BianchiIX
open Set

private theorem BianchiIX.stableRescaledSecondDifferential_center_tail {y : StableState} {c a t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| < 1 / 40)
    (hu : |y 1| < 1 / 200) (hw : |y 2| < 1 / 200) (ha : 0 ≤ a) (hat : a ≤ t)
    (v w : StableState) :
    |stableRescaledSecondDifferential (c + 1) y t v w 0 -
      stableRescaledSecondDifferential (c + 1) y a v w 0| ≤
        4 * stableSecondCenterBudget y * ‖v‖ * ‖w‖ * Real.exp (-a / 4) := by
  let C := stableSecondCenterBudget y * ‖v‖ * ‖w‖
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (stableSecondCenterBudget_nonneg y) (norm_nonneg v)) (norm_nonneg w)
  have hK : 0 < c + 1 := by linarith
  have hf (r : ℝ) (hr : r ∈ Icc a t) := hasDerivAt_pi.mp
    (hasDerivAt_stableSecondIntegral_apply hK hc hm.le hu.le hw.le (ha.trans hr.1) v w) 0
  have hcont : Continuous (fun r : ℝ => C * Real.exp (-r / 4)) := by fun_prop
  have H := abs_sub_le_integral_bound hat hf hcont.continuousOn
    (fun r hr => stableRescaledSecondDifferential_center_rate hc hm hu hw (ha.trans hr.1) v w)
  have HI := integral_le_of_exp_decay (f := fun r : ℝ => C * Real.exp (-r / 4))
    (B := C * Real.exp (-a / 4)) (c := (1 / 4 : ℝ)) hat (by norm_num)
    (by positivity) hcont.continuousOn (fun r _ => ?_)
  · rw [stableRescaledSecondDifferential_eq_integral hK hc hm hu hw (ha.trans hat) v w,
      stableRescaledSecondDifferential_eq_integral hK hc hm hu hw ha v w]
    exact H.trans (by convert! HI using 1; dsimp [C]; ring)
  · have heq : C * Real.exp (-r / 4) =
        (C * Real.exp (-a / 4)) * Real.exp (-(1 / 4) * (r - a)) := by
      calc
        C * Real.exp (-r / 4) = C * Real.exp (-a / 4 + -(1 / 4) * (r - a)) := by
          congr 1
          congr 1
          ring
        _ = (C * Real.exp (-a / 4)) * Real.exp (-(1 / 4) * (r - a)) := by
          rw [Real.exp_add]
          ring
    exact heq.le

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.continuousOn_stableCenterSecondDifferential {c s : ℝ} (hc : 2 ≤ c) (hs : 0 ≤ s) :
    ContinuousOn (fun y => stableCenterSecondDifferential c y s) (stableParameterDomain c) := by
  intro y hy
  have hmap : ContinuousAt (fun z : StableState => (z, s)) y :=
    continuousAt_id.prodMk continuousAt_const
  have H := (continuousAt_stableRescaledSecondDifferential (by linarith : 0 < c + 1)
    hc hy.1.le hy.2.1.le hy.2.2.le hs).comp (f := fun z : StableState => (z, s)) hmap
  exact (continuousAt_const.clm_comp H).continuousWithinAt

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableCenterSecondDifferential_tail {y : StableState} {c a t : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| < 1 / 40)
    (hu : |y 1| < 1 / 200) (hw : |y 2| < 1 / 200) (ha : 0 ≤ a) (hat : a ≤ t) :
    ‖stableCenterSecondDifferential c y t - stableCenterSecondDifferential c y a‖ ≤
      4 * stableSecondCenterBudget y * Real.exp (-a / 4) := by
  have hC := stableSecondCenterBudget_nonneg y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change |stableRescaledSecondDifferential (c + 1) y t v w 0 -
    stableRescaledSecondDifferential (c + 1) y a v w 0| ≤ _
  convert! stableRescaledSecondDifferential_center_tail hc hm hu hw ha hat v w using 1
  ring

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableSecondCenterBudget_decay (y : StableState) :
    Tendsto (fun t : ℝ => 4 * stableSecondCenterBudget y * Real.exp (-t / 4)) atTop (𝓝 0) := by
  have H := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) tendsto_id)).const_mul
      (4 * stableSecondCenterBudget y)
  convert! H using 1
  · ext t
    simp only [Function.comp_def, id_eq]
    congr 2
    ring
  · simp

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableCenterSecondDifferential_tendsto {y : StableState} {c : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| < 1 / 40)
    (hu : |y 1| < 1 / 200) (hw : |y 2| < 1 / 200) :
    Tendsto (stableCenterSecondDifferential c y) atTop
      (𝓝 (stableCenterSecondDifferentialLimit c y)) := by
  have hC : CauchySeq (stableCenterSecondDifferential c y) := by
    apply (Metric.cauchySeq_iff' (u := stableCenterSecondDifferential c y)).mpr
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((stableSecondCenterBudget_decay y).eventually (gt_mem_nhds hε))
    refine ⟨max R 0, fun t ht => ?_⟩
    rw [dist_eq_norm (stableCenterSecondDifferential c y t)
      (stableCenterSecondDifferential c y (max R 0))]
    exact (stableCenterSecondDifferential_tail hc hm hu hw (le_max_right _ _) ht).trans_lt
      (hR _ (le_max_left _ _))
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hC
  have heq : stableCenterSecondDifferentialLimit c y = L := hL.limUnder_eq
  rwa [heq]

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableCenterSecondDifferentialLimit_tail {y : StableState} {c a : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| < 1 / 40)
    (hu : |y 1| < 1 / 200) (hw : |y 2| < 1 / 200) (ha : 0 ≤ a) :
    ‖stableCenterSecondDifferentialLimit c y - stableCenterSecondDifferential c y a‖ ≤
      4 * stableSecondCenterBudget y * Real.exp (-a / 4) := by
  let : ContinuousSub (StableState →L[ℝ] (StableState →L[ℝ] ℝ)) :=
    IsTopologicalAddGroup.to_continuousSub (G := StableState →L[ℝ] (StableState →L[ℝ] ℝ))
  have hlim : Tendsto (fun t : ℝ => stableCenterSecondDifferential c y t - stableCenterSecondDifferential c y a)
      atTop (𝓝 (stableCenterSecondDifferentialLimit c y - stableCenterSecondDifferential c y a)) :=
    (stableCenterSecondDifferential_tendsto hc hm hu hw).sub_const (stableCenterSecondDifferential c y a)
  have hnorm : Tendsto (fun t : ℝ => ‖stableCenterSecondDifferential c y t - stableCenterSecondDifferential c y a‖)
      atTop (𝓝 ‖stableCenterSecondDifferentialLimit c y - stableCenterSecondDifferential c y a‖) :=
    Tendsto.norm (E := StableState →L[ℝ] (StableState →L[ℝ] ℝ)) hlim
  apply le_of_tendsto hnorm
  filter_upwards [eventually_ge_atTop a] with t ht
  exact stableCenterSecondDifferential_tail hc hm hu hw ha ht

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableSecondCenterBudget_uniform {y : StableState}
    (hu : |y 1| ≤ 1 / 200) (hw : |y 2| ≤ 1 / 200) :
    stableSecondCenterBudget y ≤ 80000 * (Real.exp 6) ^ 3 + 10000 * (Real.exp 6) ^ 2 := by
  have hb : 192 * (|y 1| + |y 2|) ≤ 2 := by linarith
  have he : Real.exp (512 * (|y 1| + |y 2|)) ≤ Real.exp 6 :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  have h3 := pow_le_pow_left₀ (Real.exp_pos _).le he 3
  have H := mul_le_mul hb
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 40000))
    (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
  unfold stableSecondCenterBudget
  nlinarith only [H, h2]

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.stableCenterSecondDifferential_uniform {c : ℝ} (hc : 2 ≤ c) :
    TendstoUniformlyOn (fun n : ℕ => fun y => stableCenterSecondDifferential c y n)
      (stableCenterSecondDifferentialLimit c) atTop (stableParameterDomain c) := by
  let B := 80000 * (Real.exp 6) ^ 3 + 10000 * (Real.exp 6) ^ 2
  have hdec : Tendsto (fun n : ℕ => 4 * B * Real.exp (-(n : ℝ) / 4)) atTop (𝓝 0) := by
    have H := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) tendsto_natCast_atTop_atTop)).const_mul (4 * B)
    convert! H using 1
    · ext n
      simp only [Function.comp_def]
      congr 2
      ring
    · simp
  apply (Metric.tendstoUniformlyOn_iff
    (F := fun n : ℕ => fun y => stableCenterSecondDifferential c y n)
    (f := stableCenterSecondDifferentialLimit c)).mpr
  intro ε hε
  filter_upwards [hdec.eventually (gt_mem_nhds hε)] with n hn
  intro y hy
  rw [dist_eq_norm (stableCenterSecondDifferentialLimit c y) (stableCenterSecondDifferential c y n)]
  have H := stableCenterSecondDifferentialLimit_tail hc hy.1 hy.2.1 hy.2.2 (Nat.cast_nonneg n)
  have H' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (stableSecondCenterBudget_uniform hy.2.1.le hy.2.2.le)
      (by norm_num : (0 : ℝ) ≤ 4)) (Real.exp_pos (-(n : ℝ) / 4)).le
  exact H.trans_lt (H'.trans_lt hn)

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.continuousOn_stableCenterSecondDifferentialLimit {c : ℝ} (hc : 2 ≤ c) :
    ContinuousOn (stableCenterSecondDifferentialLimit c) (stableParameterDomain c) :=
  (stableCenterSecondDifferential_uniform hc).continuousOn
    (Eventually.of_forall (fun n : ℕ => continuousOn_stableCenterSecondDifferential hc (Nat.cast_nonneg n))).frequently

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.contDiffAt_stableCenterDifferentialLimit_one {y : StableState} {c : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| < 1 / 40)
    (hu : |y 1| < 1 / 200) (hw : |y 2| < 1 / 200) :
    ContDiffAt ℝ 1 (stableCenterDifferentialLimit c) y := by
  apply contDiffAt_one_iff.mpr
  refine ⟨stableCenterSecondDifferentialLimit c, stableParameterDomain c,
    (isOpen_stableParameterDomain c).mem_nhds ⟨hm, hu, hw⟩,
    continuousOn_stableCenterSecondDifferentialLimit hc, ?_⟩
  intro z hz
  exact hasFDerivAt_stableCenterDifferentialLimit hc hz.1 hz.2.1 hz.2.2

end
end

theorem solution {y : StableState} {c : ℝ}
    (hc : 2 ≤ c) (hm : |y 0 - c| < 1 / 40)
    (hu : |y 1| < 1 / 200) (hw : |y 2| < 1 / 200) :
    ContDiffAt ℝ 2 (fun z : StableState => stableBoundaryProjection (z 0) (z 1) (z 2)) y := by
  change ContDiffAt ℝ ((1 : ℕ) + 1) _ y
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨stableCenterDifferentialLimit c, ⟨stableParameterDomain c,
    (isOpen_stableParameterDomain c).mem_nhds ⟨hm, hu, hw⟩, ?_⟩,
    contDiffAt_stableCenterDifferentialLimit_one hc hm hu hw⟩
  intro z hz
  exact hasFDerivAt_stableBoundaryProjection_in_band hc hz.1 hz.2.1 hz.2.2
