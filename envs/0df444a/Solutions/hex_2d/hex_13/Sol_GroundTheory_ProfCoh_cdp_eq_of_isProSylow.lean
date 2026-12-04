-- Prove2me | solution 1 for GroundTheory.ProfCoh.cdp_eq_of_isProSylow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:51:02.386502+00:00
-- url     : https://prove2.me/submissions/5ac50deb-edd4-4acc-9ac1-de4ffcec6955

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
import Theorems.hex_77.hex_f0.Thm_GroundTheory_ProfCoh_cdp_closedSubgroup_eq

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
open CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : p.Prime) {P : Subgroup G} (hP : IsProSylow p P) :
    cdp p P = cdp p G :=
  cdp_closedSubgroup_eq hp hP.1 hP.2.2
end GroundTheory.ProfCoh
