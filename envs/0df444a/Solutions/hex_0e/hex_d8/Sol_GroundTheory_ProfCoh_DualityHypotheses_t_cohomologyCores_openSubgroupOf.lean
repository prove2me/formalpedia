-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.t_cohomologyCores_openSubgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:38:25.55715+00:00
-- url     : https://prove2.me/submissions/5c96d76b-2dfd-49f4-9f80-0c34ac8e7fc5

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_4f.hex_1c.Thm_GroundTheory_ProfCoh_cohomologyCoresLE_eq
import Theorems.hex_8a.hex_4c.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_resSubgroupOfHom_comp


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
theorem _root_.solution (U V : OpenSubgroup G) (hVU : V ≤ U)
    (z : cohomology (Rep.res (openSubgroupOf U V : Subgroup (U : Subgroup G)).subtype
      (Rep.res (U : Subgroup G).subtype D)) 2) :
    H.t U ((cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype D) 2).hom z) =
      H.t V ((fromSubgroupOf hVU D 2).hom z) := by
  rw [← H.t_cores U V hVU, cohomologyCoresLE_eq]
  congr 1
  have h := congrArg (fun φ => φ.hom z)
    (cohomologyMapAlong_resSubgroupOfHom_comp (show (V : Subgroup G) ≤ U from hVU) D 2)
  change (cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype D) 2).hom z =
    (cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype D) 2).hom
      ((cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe
        (show (V : Subgroup G) ≤ U from hVU)).toMonoidHom (continuous_subgroupOfEquivOfLe _)
          (resSubgroupOfInvHom _ D) 2).hom ((fromSubgroupOf hVU D 2).hom z))
  congr 1
  exact h.symm
end GroundTheory.ProfCoh.DualityHypotheses
