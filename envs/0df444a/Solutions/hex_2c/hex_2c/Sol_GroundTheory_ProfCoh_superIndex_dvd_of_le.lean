-- Prove2me | solution 1 for GroundTheory.ProfCoh.superIndex_dvd_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T04:50:30.605217+00:00
-- url     : https://prove2.me/submissions/81082a3c-1999-4551-a6ab-e4e43226e138

import Mathlib
import Definitions.hex_02.hex_a0.Def_GroundTheory_ProfiniteCohomology_OpenNormal
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Theorems.hex_78.hex_4f.Thm_GroundTheory_ProfCoh_superIndex_eq_mul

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
open Topology
variable {G : Type*} [Group G]
variable [TopologicalSpace G]
variable [IsTopologicalGroup G] [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution [TotallyDisconnectedSpace G] {K H : Subgroup G} (hKH : K ≤ H) :
    superIndex H ∣ superIndex K :=
  ⟨superRelIndex K H, superIndex_eq_mul hKH⟩
end GroundTheory.ProfCoh
