-- Prove2me | solution 1 for Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect.sourceFreeAngularWeightedMeanZero_le_resolventDefect_range_closure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:18.423054+00:00
-- url     : https://prove2.me/submissions/06a0c6ce-0221-4876-a514-d427ea537039

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
import Theorems.hex_94.hex_ac.Thm_Ehrhart_WeightedTorusBrascampLieb_angularWeakScalarResolventCLM_defect_range_closure
import Theorems.hex_e1.hex_6b.Thm_Ehrhart_ArbitraryBodyOneSidedAngularResolventDefect_angularWeakResolventFixedSpace_le_sourceFreeConstants
import Theorems.hex_07.hex_22.Thm_Ehrhart_ArbitraryBodyOneSidedAngularResolventDefect_sourceFreeAngularWeightedMeanZero_eq_constant_orthogonal

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect
open Set Function Filter MeasureTheory Matrix
open WeightedTorusHilbert JetEnvelopeSlopeConvergence LogPartitionConvexity WeightedTorusDolbeault
open WeightedTorusBrascampLieb ArbitraryBodyOneSidedAngularWeightedKernel
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  Topology ContDiff
namespace Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect
theorem _root_.solution
    {n : ℕ} (K : CenteredBody n)
    {a : LogTorus n → ℝ}
    [IsFiniteMeasure (angularWeightedTorusMeasure a)]
    (ha : Continuous a)
    {C : ℝ}
    (hupper : ∀ q : LogTorus n,
      a q ≤ SupportFunction.supportFunction
        K.carrier q.1 + C) :
    sourceFreeAngularWeightedMeanZeroSubmodule a ≤
      ((ContinuousLinearMap.id ℂ (angularWeightedScalarL2 a) -
        angularWeakScalarResolventCLM a).range).topologicalClosure := by
  rw [angularWeakScalarResolventCLM_defect_range_closure,
    sourceFreeAngularWeightedMeanZero_eq_constant_orthogonal]
  exact Submodule.orthogonal_le
    (angularWeakResolventFixedSpace_le_sourceFreeConstants
      K ha hupper)
end Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect
