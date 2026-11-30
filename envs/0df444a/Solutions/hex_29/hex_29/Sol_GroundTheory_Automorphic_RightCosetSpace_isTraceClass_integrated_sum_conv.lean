-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isTraceClass_integrated_sum_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:17.470563+00:00
-- url     : https://prove2.me/submissions/295e222c-24c5-4548-bca3-0a3afc1e5a27

import Mathlib
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
import Definitions.hex_37.hex_33.Def_GroundTheory_AutomorphicForms_CompactFormulaSums
import Theorems.hex_c0.hex_12.Thm_GroundTheory_Automorphic_UnitaryRep_ccToL1_sum
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_3c.hex_aa.Thm_GroundTheory_Automorphic_RightCosetSpace_isTraceClass_integrated_conv
import Theorems.hex_97.hex_f1.Thm_GroundTheory_Automorphic_isTraceClass_iff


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
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution {ι : Type*} (s : Finset ι)
    (φ ψ : ι → CompactlySupportedContinuousMap G ℂ) :
    IsTraceClass ((rightRegularRep Γ μ).integrated μ
      (UnitaryRep.ccToL1 μ (∑ i ∈ s, conv μ (φ i) (ψ i)))) := by
  classical
  rw [UnitaryRep.ccToL1_sum, map_sum]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, isTraceClass_iff, traceNorm_zero]
    exact ENNReal.zero_lt_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (isTraceClass_integrated_conv Γ μ (φ a) (ψ a)).add ih
end GroundTheory.Automorphic.RightCosetSpace
