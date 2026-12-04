-- Prove2me | solution 1 for GroundTheory.ProfCoh.CompactDualityHypotheses.compactGroupDualityHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:18:10.118323+00:00
-- url     : https://prove2.me/submissions/3f6801e5-1068-4af7-9187-18b764570a10

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_60.hex_c4.Thm_GroundTheory_ProfCoh_CompactDualityHypotheses_bijective_compactDualityMap_coind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactDualityHypotheses
variable (H : CompactDualityHypotheses φ n D t U₀)
include H
namespace GroundTheory.ProfCoh.CompactDualityHypotheses
theorem _root_.solution : CompactGroupDualityHypotheses φ n D t U₀ where
  nonempty_addEquiv := H.nonempty_addEquiv
  subsingleton_four := H.subsingleton_four
  bijective_coind U hU _ _ h := H.bijective_compactDualityMap_coind U hU h
end GroundTheory.ProfCoh.CompactDualityHypotheses
