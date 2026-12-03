-- Prove2me | solution 1 for GroundTheory.ProfCoh.inv_mul_mem_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:01:31.448593+00:00
-- url     : https://prove2.me/submissions/b9df9889-4680-4a9b-bb8e-4f9429263d7a

import Mathlib
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Topology
universe u
variable {G : Type u} [Group G] {H V : Subgroup G} [hVn : V.Normal]
omit hVn
namespace GroundTheory.ProfCoh
theorem _root_.solution {a b : G} (h : a⁻¹ * b ∈ V) : b⁻¹ * a ∈ V := by
  have := V.inv_mem h
  rwa [mul_inv_rev, inv_inv] at this
end GroundTheory.ProfCoh
