-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodTwoAddHom_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:41:48.849145+00:00
-- url     : https://prove2.me/submissions/3fa4162e-e6ff-46db-a8a8-c5301edc7b69

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex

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
open CategoryTheory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {W : Type u} [Group W]
namespace GroundTheory.ProfCoh
theorem _root_.solution {N : Type*} [AddCommGroup N] (m : N) (hm : 2 • m = 0) :
    zmodTwoAddHom m hm 1 = m := by
  have h := zmodTwoAddHom_intCast m hm 1
  rwa [Int.cast_one, one_zsmul] at h
end GroundTheory.ProfCoh
