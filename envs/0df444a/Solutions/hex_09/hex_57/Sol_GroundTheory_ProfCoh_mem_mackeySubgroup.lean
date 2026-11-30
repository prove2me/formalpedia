-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_mackeySubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:51:00.033777+00:00
-- url     : https://prove2.me/submissions/8b827675-9ad5-459e-9b8e-f1eda3a3aa21

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : G) (h : H) :
    h ∈ mackeySubgroup U ι x ↔ x * ι h * x⁻¹ ∈ U :=
  Iff.rfl
end GroundTheory.ProfCoh
