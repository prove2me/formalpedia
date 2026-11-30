-- Prove2me | solution 1 for BianchiIX.exists_restartShearConnection_phase_error
-- status  : ACCEPTED   (prove)
-- author  : @trppppp
-- created : 2026-11-06T04:55:56.376223+00:00
-- url     : https://prove2.me/submissions/1523382e-c738-40a9-ba76-eb82e4298827

import Definitions.hex_f6.hex_70.Def_BianchiIX_Algebra_Flow
import Definitions.hex_85.hex_e6.Def_BianchiIX_Analysis_CoreGrowthBudget
import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_42.hex_57.Def_BianchiIX_Algebra_Projective
import Definitions.hex_75.hex_26.Def_BianchiIX_Algebra_CoreAngle
import Definitions.hex_68.hex_e7.Def_BianchiIX_SectionRestartData
import Definitions.hex_0d.hex_62.Def_BianchiIX_Dynamics_WallEvolution
import Definitions.hex_44.hex_84.Def_BianchiIX_Dynamics_ProjectiveState
import Definitions.hex_aa.hex_9b.Def_BianchiIX_Dynamics_ProjectiveRegularity
import Definitions.hex_30.hex_8e.Def_BianchiIX_Dynamics_MaximalFlow
import Definitions.hex_8f.hex_60.Def_BianchiIX_Dynamics_CoreAngle
import Definitions.hex_38.hex_b2.Def_BianchiIX_Dynamics_CoreCoordinateDifferential
import Definitions.hex_d8.hex_41.Def_BianchiIX_Dynamics_Events
import Definitions.hex_c2.hex_b6.Def_BianchiIX_Dynamics_ProjectiveFlowVariation
import Definitions.hex_b0.hex_88.Def_BianchiIX_Dynamics_CoreEntry
import Definitions.hex_f5.hex_9c.Def_BianchiIX_Dynamics_ConnectionEvents
import Definitions.hex_10.hex_b8.Def_BianchiIX_Dynamics_ConnectionReturn
import Definitions.hex_68.hex_ee.Def_BianchiIX_Dynamics_ConnectionReturnValues
import Definitions.hex_30.hex_f0.Def_BianchiIX_EraReturnData
import Definitions.hex_98.hex_bb.Def_BianchiIX_Dynamics_ConnectionPhysicalReturn
import Definitions.hex_1f.hex_fb.Def_BianchiIX_Dynamics_CoreConnectionChart
import Definitions.hex_72.hex_ed.Def_BianchiIX_ShearTransportData
import Theorems.hex_11.hex_cb.Thm_BianchiIX_exists_partialCoreDownwardConnection_phase_error
import Theorems.hex_45.hex_4c.Thm_BianchiIX_exists_partialCore_downward_radius_response
import Theorems.hex_c2.hex_ad.Thm_BianchiIX_exists_restartShearPartialCore_radial_data
import Theorems.hex_6e.hex_7c.Thm_BianchiIX_fromProjectiveState_toProjectiveState
import Theorems.hex_25.hex_3c.Thm_BianchiIX_normalizedMaxCurve_shift
import Theorems.hex_56.hex_22.Thm_BianchiIX_normalizedMaxCurve_wall_sign
import Theorems.hex_c2.hex_f6.Thm_BianchiIX_normalizedMaxDomain_contains_Ici_of_constraint
import Theorems.hex_b2.hex_26.Thm_BianchiIX_normalized_constraint_constant
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open BianchiIX
open Set

section
noncomputable section
open BianchiIX

private theorem BianchiIX.coreBootstrap_wall_bound {k u : ℝ} (hk : 6 ≤ k) (hu : u ≤ (1 / 10000) / k) :
    u ≤ 1 / 60000 := by
  have hk0 : 0 < k := by linarith
  exact hu.trans ((div_le_iff₀ hk0).mpr (by linarith))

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
open Set Filter
open scoped Topology

private theorem BianchiIX.restartSectionChart_constraint {h : ℝ} {Z : RestartCenterState}
    (hZ : 0 ≤ restartSectionRadicand h Z) : stateConstraint (restartSectionChart h Z) = 1 := by
  have H := Real.sq_sqrt hZ
  dsimp [stateConstraint, constraint, shearSq, restartSectionChart]
  rw [neg_sq, H]
  unfold restartSectionRadicand
  ring

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.partialCoreDownwardReturnTime_eq {y : ProjectiveState} {T : ℝ}
    (hT : IsLeast {t | 0 < t ∧ t ∈ normalizedMaxDomain (fromProjectiveState y) 0 ∧
      projectiveOriginalFlow y 0 t 2 = 1 ∧
      normalizedEventRate projectiveActiveWall (fromProjectiveState y) 0 t < 0} T) :
    partialCoreDownwardReturnTime y = T := hT.csInf_eq

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.partialCoreDownwardReturnTime_eventuallyEq {y : ProjectiveState} {τ : ProjectiveState → ℝ}
    (hτ : ∀ᶠ z in 𝓝 y, IsLeast {t | 0 < t ∧ t ∈ normalizedMaxDomain (fromProjectiveState z) 0 ∧
      projectiveOriginalFlow z 0 t 2 = 1 ∧
      normalizedEventRate projectiveActiveWall (fromProjectiveState z) 0 t < 0} (τ z)) :
    partialCoreDownwardReturnTime =ᶠ[𝓝 y] τ := hτ.mono fun _ h => partialCoreDownwardReturnTime_eq h

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.partialCoreDownwardReturn_regular {k : ℝ} {y : ProjectiveState}
    (hk : 6 ≤ k) (hy : coreRegion k y) (hR : coreRadius (y 0) (y 2) = k)
    (hV : 1 < y 2 ∨ (y 2 = 1 ∧ 1 ≤ y 0)) :
    IsLeast {t | 0 < t ∧ projectiveOriginalFlow y 0 t 2 = 1} (partialCoreDownwardReturnTime y) ∧
      ContDiffAt ℝ 2 partialCoreDownwardReturnTime y ∧ ContDiffAt ℝ 2 partialCoreDownwardReturnState y ∧
      (∀ᶠ z in 𝓝 y,
        IsLeast {t | 0 < t ∧ t ∈ normalizedMaxDomain (fromProjectiveState z) 0 ∧
          projectiveOriginalFlow z 0 t 2 = 1 ∧
          normalizedEventRate projectiveActiveWall (fromProjectiveState z) 0 t < 0}
            (partialCoreDownwardReturnTime z) ∧
        ∀ t ∈ Icc 0 (partialCoreDownwardReturnTime z), t ∈ normalizedMaxDomain (fromProjectiveState z) 0 ∧
          0 < 1 + normalizedMaxCurve (fromProjectiveState z) 0 t 0) ∧
      ∀ w : ProjectiveState,
        let v := fderiv ℝ toCoreAngleState y w
        let dz := fderiv ℝ projectiveCoreAngle y w
        |(fderiv ℝ partialCoreDownwardReturnState y w) 0 - v 0| ≤ 4096 * coreVariationBound *
          (|v 1| + (y 1 + y 2 * y 3) * (|v 0| + |v 2|) / k +
            (k * y 1 + (y 2 * y 3) ^ 2 / k) * |dz|) := by
  obtain ⟨T, _, hfirst, τ, hτ, hcτ, hnear, hcF, Hbound⟩ :=
    exists_partialCore_downward_radius_response hk hy hR hV
  have heq := partialCoreDownwardReturnTime_eventuallyEq (hnear.mono fun _ h => h.1)
  have hstate : partialCoreDownwardReturnState =ᶠ[𝓝 y] fun z =>
      toCoreAngleState (projectiveOriginalFlow z 0 (τ z)) := by
    filter_upwards [heq] with z hz
    simp only [partialCoreDownwardReturnState, hz]
  refine ⟨?_, hcτ.congr_of_eventuallyEq heq, hcF.congr_of_eventuallyEq hstate, ?_, ?_⟩
  · rw [heq.self_of_nhds, hτ]
    exact hfirst
  · filter_upwards [hnear, heq] with z hz ht
    simpa only [ht] using hz
  · intro w
    rw [hstate.fderiv_eq]
    exact Hbound w

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.restartFastShearProjectiveEntry_flow {h s σ n₂ n₃ ρ t : ℝ}
    (hrad : 0 ≤ restartSectionRadicand h (restartShearCurve σ n₂ n₃ ρ))
    (hs : 0 ≤ s) (hA : 0 < restartFastShearHeight h s σ n₂ n₃ ρ) (ht : 0 ≤ t) :
    projectiveOriginalFlow (restartFastShearProjectiveEntry h s σ n₂ n₃ ρ) 0 t =
      toProjectiveState (normalizedMaxCurve (restartSectionChart h (restartShearCurve σ n₂ n₃ ρ)) 0 (s + t)) := by
  have hc := restartSectionChart_constraint hrad
  have hdom := normalizedMaxDomain_contains_Ici_of_constraint hc 0 hs
  have hbase := fromProjectiveState_toProjectiveState hA.ne'
    ((normalizedMaxCurve_constraint hdom).trans hc)
  have H := normalizedMaxCurve_shift (by simpa only [zero_add] using hdom)
    (normalizedMaxDomain_contains_Ici_of_constraint hc 0 (add_nonneg ht hs))
  simp only [zero_add] at H
  change toProjectiveState (normalizedMaxCurve
    (fromProjectiveState (toProjectiveState (normalizedMaxCurve _ 0 s))) 0 t) = _
  rw [hbase, H, add_comm t s]

end
end

/-- Amplitude-sensitive E.28 on the actual shear family, with the canonical downward event on the original orbit. -/
theorem solution :
    ∃ hstar > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ) hstar,
      ∀ q P : ℝ, 3 < q → 4 < P → ∃ astar > (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) astar,
        ∀ ε n₂ n₃ : ℝ, (0 ≤ ε ∧ ε ≤ 1 / 64) →
          (0 ≤ n₂ ∧ n₂ ≤ 2 * ε * a) → (0 < n₃ ∧ n₃ ≤ 2 * ε * a) →
          n₃ ≤ a ^ P → ∀ ρ ∈ Icc a (2 * a),
            let s := q / 2 * Real.log (1 / a)
            let Y := restartFastShearProjectiveEntry h s 1 n₂ n₃
            let k := restartFastShearCoreRadius h s 1 n₂ n₃
            let U := Y ρ 1
            let W := Y ρ 2 * Y ρ 3
            let T := partialCoreDownwardReturnTime (Y ρ)
            let out := fun b => projectiveOriginalFlow (Y b) 0 (partialCoreDownwardReturnTime (Y b))
            let f := fun b => coreRadius (out b 0) (out b 2)
            let p := fun b => coreExitConnectionParameters ![f b, out b 1, out b 3]
            let Δ := fun b => connectionReturnPhaseError (p b)
            let g := fun b => connectionReturnPhysicalState (p b) 0
            let E := 16 * K + 4 * (4096 * coreVariationBound) * K ^ 2 + C
            let R := fun b => 2 / g b - (2 / k b) / (1 - 2 / k b)
            1 ≤ Y ρ 2 →
            0 < T ∧ IsLeast {t | s < t ∧ toProjectiveState
              (normalizedMaxCurve (restartSectionChart h (restartShearCurve 1 n₂ n₃ ρ)) 0 t) 2 = 1} (s + T) ∧
            connectionReturnValid (p ρ) ∧ connectionReturnState (p ρ) = toProjectiveState
              (normalizedMaxCurve (restartSectionChart h (restartShearCurve 1 n₂ n₃ ρ)) 0
                (s + T + connectionReturnTime (p ρ))) ∧
            a ≤ 1 ∧ 6 ≤ k ρ ∧ 2 / (K * a) ≤ k ρ ∧ k ρ ≤ K / a ∧
            0 < U ∧ (0 < W ∧ W ≤ 1) ∧ U + W ≤ K * a ∧
            DifferentiableAt ℝ k ρ ∧ DifferentiableAt ℝ f ρ ∧
            |f ρ - k ρ| ≤ 16 * K * (U + a * W ^ 2) ∧
            |deriv (fun b => f b - k b) ρ| ≤ 4 * (4096 * coreVariationBound) * K ^ 2 * (U + a * W) / a ^ 2 ∧
            DifferentiableAt ℝ Δ ρ ∧ |Δ ρ| ≤ C * a * (U + W ^ 2) ∧ |deriv Δ ρ| ≤ C * (U + W ^ 2) ∧
            DifferentiableAt ℝ g ρ ∧ k ρ / 4 ≤ g ρ ∧
            DifferentiableAt ℝ R ρ ∧ |R ρ| ≤ 8 * E * K ^ 2 * a ^ 2 * (U + a * W ^ 2) ∧
            |deriv R ρ| ≤ (8 * E * K ^ 2 + 32 * E * K ^ 4) * (U + a * W) := by
  obtain ⟨hstar, hhstar, K, hK, Hdata⟩ := exists_restartShearPartialCore_radial_data
  obtain ⟨C, hC, Hphase⟩ := exists_partialCoreDownwardConnection_phase_error hK
  have hK0 : 0 < K := by linarith only [hK]
  refine ⟨hstar, hhstar, K, hK, C, hC, ?_⟩
  intro h hh q P hq hP
  obtain ⟨astar, hastar, Ha⟩ := Hdata h hh q P hq hP
  refine ⟨astar, hastar, ?_⟩
  intro a ha ε n₂ n₃ hε h₂ h₃ h₃P ρ hρ s Y k U W T out f p Δ g E R hv
  obtain ⟨ha1, hs, hrad, hdom, hA, hY, hk, hy, hvcase, hz, hsum,
    hklo, hkhi, hdk, _, hdU, hdW, hdz⟩ :=
    Ha a ha ε n₂ n₃ hε h₂ ⟨h₃.1.le, h₃.2⟩ h₃P ρ hρ hv
  let x := restartSectionChart h (restartShearCurve 1 n₂ n₃ ρ)
  have hc : stateConstraint x = 1 := restartSectionChart_constraint hrad.le
  have hpos (i : Fin 3) (hi : 0 < wallValue i x) :
      0 < wallValue i (normalizedMaxCurve x 0 s) := by
    have H := normalizedMaxCurve_wall_sign hc hs i
    have Hnn := H.2.mpr hi.le
    have Hne : wallValue i (normalizedMaxCurve x 0 s) ≠ 0 := fun hz => hi.ne' (H.1.mp hz)
    exact lt_of_le_of_ne Hnn (Ne.symm Hne)
  have hU : 0 < U := div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hpos 0 hh.1)) hA
  have hw : 0 < Y ρ 3 := div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hpos 2 h₃.1)) hA
  have hW : 0 < W := mul_pos (zero_lt_one.trans_le hv) hw
  have hW1 : W ≤ 1 := (coreBootstrap_wall_bound hk hy.2.2.2.2).trans (by norm_num)
  have hk0 : 0 < k ρ := by linarith only [hk]
  have hki : 1 / k ρ ≤ K * a := by
    apply (div_le_iff₀ hk0).mpr
    nlinarith only [(div_le_iff₀ (mul_pos hK0 ha.1)).mp hklo]
  have hkZ : 2 * Real.cosh 0 ≤ k ρ := by rw [Real.cosh_zero]; linarith only [hk]
  obtain ⟨hvalid, Hconn, Hrest⟩ := Hphase ⟨ha.1, ha1⟩ (le_refl (0 : ℝ)) hY
    hk hy hvcase hkZ hz hU hW hklo hkhi hdk hdU hdW hdz
  have hfirst := (partialCoreDownwardReturn_regular hk hy rfl hvcase).1
  have hT : 0 < T := hfirst.1.1
  have htc : 0 < connectionReturnTime (p ρ) := hvalid.1.1.1
  have Hflow (t : ℝ) (ht : 0 ≤ t) := restartFastShearProjectiveEntry_flow hrad.le hs hA ht
  have Hfast := Hflow (T + connectionReturnTime (p ρ)) (add_nonneg hT.le htc.le)
  refine ⟨hT, ?_, hvalid, ?_, ha1, hk, hklo, hkhi, hU, ⟨hW, hW1⟩, hsum.trans hki, Hrest⟩
  · refine ⟨⟨by linarith only [hT], ?_⟩, ?_⟩
    · rw [← Hflow T hT.le]
      exact hfirst.1.2
    · intro t ht
      have hsub : 0 < t - s := sub_pos.mpr ht.1
      have HF := Hflow (t - s) hsub.le
      rw [add_sub_cancel] at HF
      have Hleast := hfirst.2 ⟨hsub, by rw [HF]; exact ht.2⟩
      linarith only [Hleast]
  · exact (Hconn.trans Hfast).trans (by rw [add_assoc])
