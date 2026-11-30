-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.measure_fundamentalDomain_pos_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:59.032541+00:00
-- url     : https://prove2.me/submissions/760c06c4-0dd8-47f2-816a-58e53c79fdb5

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure]
    [IsFiniteMeasure (quotientMeasure Γ μ)] :
    0 < μ (fundamentalDomain Γ) ∧ μ (fundamentalDomain Γ) < ⊤ := by
  have hq : quotientMeasure Γ μ univ = μ (fundamentalDomain Γ) := by
    rw [quotientMeasure, Measure.map_apply (measurable_mk Γ) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  rw [← hq]
  refine ⟨?_, measure_lt_top _ _⟩
  obtain ⟨x⟩ : Nonempty (RightCosetSpace Γ) := ⟨mk Γ 1⟩
  exact (isOpen_univ.measure_pos (quotientMeasure Γ μ) ⟨x, mem_univ x⟩)
end GroundTheory.Automorphic.RightCosetSpace
