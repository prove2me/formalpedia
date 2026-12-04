-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.groupDualityHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:54:02.364207+00:00
-- url     : https://prove2.me/submissions/025fda87-7dbb-4f88-acc6-6e8d23f591be

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_c1.hex_7f.Thm_GroundTheory_ProfCoh_exists_eq_openSubgroupOf
import Theorems.hex_b8.hex_57.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_t_cohomologyCores_openSubgroupOf
import Theorems.hex_eb.hex_0e.Thm_GroundTheory_ProfCoh_DualityHypotheses_isPerfectPairing_openSubgroupOf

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
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
include H
namespace GroundTheory.ProfCoh.DualityHypotheses
theorem _root_.solution (U : OpenSubgroup G) :
    GroupDualityHypotheses n (Rep.res (U : Subgroup G).subtype D) (H.t U).toAddMonoidHom where
  nonempty_addEquiv := H.nonempty_addEquiv
  finite_two M _ _ hM := H.finite_cohomology U M hM 2 le_rfl
  subsingleton_three M _ _ hM := H.subsingleton_cohomology_three U M hM
  bijective_cores W := by
    obtain ⟨V, hVU, rfl⟩ := exists_eq_openSubgroupOf U W
    exact H.bijective_t_cohomologyCores_openSubgroupOf U V hVU
  isPerfectPairing W := by
    obtain ⟨V, hVU, rfl⟩ := exists_eq_openSubgroupOf U W
    exact H.isPerfectPairing_openSubgroupOf U V hVU
end GroundTheory.ProfCoh.DualityHypotheses
