-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integrated_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:23.345136+00:00
-- url     : https://prove2.me/submissions/7b5179ba-3712-4586-89b7-c39eaba9155a

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Theorems.hex_d9.hex_f2.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_conv
import Theorems.hex_05.hex_ef.Thm_GroundTheory_Automorphic_RightCosetSpace_kernelOperator_eq_contKernelOp
import Theorems.hex_ad.hex_f3.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_rightRegularRep_eq_kernelOperator
import Theorems.hex_10.hex_90.Thm_GroundTheory_Automorphic_contKernelOp_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
  [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f₁ f₂ : CompactlySupportedContinuousMap G ℂ) :
    (rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ (conv μ f₁ f₂)) =
      ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f₁)).comp
        ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f₂)) := by
  rw [integrated_rightRegularRep_eq_kernelOperator, integrated_rightRegularRep_eq_kernelOperator,
    integrated_rightRegularRep_eq_kernelOperator, kernelOperator_eq_contKernelOp,
    kernelOperator_eq_contKernelOp, kernelOperator_eq_contKernelOp, quotientKernelC_conv,
    contKernelOp_comp]
end GroundTheory.Automorphic.RightCosetSpace
