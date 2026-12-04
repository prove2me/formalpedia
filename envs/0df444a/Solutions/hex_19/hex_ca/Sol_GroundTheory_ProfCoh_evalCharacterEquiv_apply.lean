-- Prove2me | solution 1 for GroundTheory.ProfCoh.evalCharacterEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:31:36.102138+00:00
-- url     : https://prove2.me/submissions/3bf5f763-45a5-40b9-82a8-7009cbb19e42

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_bb.hex_88.Def_GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply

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
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution [IsTopologicalGroup G] {σ : G} (hσ : IsZHatGenerator σ)
    (χ : Additive G →ₜ+ QZ) : evalCharacterEquiv hσ χ = χ (Additive.ofMul σ) :=
  rfl
end GroundTheory.ProfCoh
