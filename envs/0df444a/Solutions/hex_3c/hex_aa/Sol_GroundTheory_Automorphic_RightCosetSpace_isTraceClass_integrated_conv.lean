-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isTraceClass_integrated_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:05:47.440138+00:00
-- url     : https://prove2.me/submissions/d749246c-fb19-4a23-80b7-6c342360b903

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Theorems.hex_02.hex_cf.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_conv
import Theorems.hex_65.hex_03.Thm_GroundTheory_Automorphic_RightCosetSpace_isHilbertSchmidt_integrated_rightRegularRep
import Theorems.hex_7d.hex_c3.Thm_GroundTheory_Automorphic_isTraceClass_comp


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
    IsTraceClass ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ (conv μ f₁ f₂))) := by
  rw [integrated_conv]
  exact isTraceClass_comp (isHilbertSchmidt_integrated_rightRegularRep Γ μ f₁)
    (isHilbertSchmidt_integrated_rightRegularRep Γ μ f₂)
end GroundTheory.Automorphic.RightCosetSpace
