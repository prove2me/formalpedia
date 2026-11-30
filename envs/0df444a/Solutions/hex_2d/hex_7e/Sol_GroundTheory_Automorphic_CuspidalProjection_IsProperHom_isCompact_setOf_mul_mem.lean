-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.IsProperHom.isCompact_setOf_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:37:02.641433+00:00
-- url     : https://prove2.me/submissions/89b97500-2b60-4a5c-a941-f4e78f43edaa

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
open GroundTheory.Automorphic.CuspidalProjection.IsProperHom
variable (hu : IsProperHom u)
include hu
namespace GroundTheory.Automorphic.CuspidalProjection.IsProperHom
theorem _root_.solution {C : Set G} (hC : IsCompact C) (z : G) :
    IsCompact {b | u b * z ∈ C} :=
  (hu.isCompact_preimage _ (hC.image (continuous_mul_const z⁻¹))).of_isClosed_subset
    ((hC.isClosed.preimage (continuous_mul_const z)).preimage hu.continuous) fun b hb =>
      ⟨u b * z, hb, by simp⟩
end GroundTheory.Automorphic.CuspidalProjection.IsProperHom
