-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.exists_isWeilMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:34:25.716864+00:00
-- url     : https://prove2.me/submissions/6458d8b9-3cea-4d15-9815-f35808f2f419

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Theorems.hex_16.hex_84.Thm_GroundTheory_Automorphic_RightCosetSpace_isWeilMeasure_weilMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure] (γ : Γ)
    (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure] :
    ∃ ρ, IsWeilMeasure (Subgroup.centralizer {(γ : G)}) μ ν ρ :=
  ⟨_, isWeilMeasure_weilMeasure Γ μ γ ν⟩
end GroundTheory.Automorphic.RightCosetSpace
