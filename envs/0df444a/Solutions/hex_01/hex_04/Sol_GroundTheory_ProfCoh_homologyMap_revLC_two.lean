-- Prove2me | solution 1 for GroundTheory.ProfCoh.homologyMap_revLC_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T00:58:39.572612+00:00
-- url     : https://prove2.me/submissions/f1b2203a-0029-42b2-b2c0-337907eb8ca7

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_64.hex_6b.Thm_GroundTheory_ProfCoh_homologyMap_hom_apply_eq_self
import Theorems.hex_d8.hex_46.Thm_GroundTheory_ProfCoh_d_iCycles_hom_apply
import Theorems.hex_17.hex_77.Thm_GroundTheory_ProfCoh_revLC_two_sub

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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (y : cohomology A 2) :
    (HomologicalComplex.homologyMap (revLC A) 2).hom y = y :=
  homologyMap_hom_apply_eq_self (revLC A) 1 (fun z => ⟨revHtpyTwoLC (((cochainsComplex A).iCycles 2).hom z),
    revLC_two_sub _ (d_iCycles_hom_apply _ 2 3 z)⟩) y
end GroundTheory.ProfCoh
