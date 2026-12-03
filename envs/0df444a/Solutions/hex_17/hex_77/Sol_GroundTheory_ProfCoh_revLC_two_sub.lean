-- Prove2me | solution 1 for GroundTheory.ProfCoh.revLC_two_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:53:32.35459+00:00
-- url     : https://prove2.me/submissions/5d368e90-ec5d-4c26-a91d-c352de0ab295

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_09.hex_eb.Thm_GroundTheory_ProfCoh_cochainOf_revLC
import Theorems.hex_f3.hex_20.Thm_GroundTheory_ProfCoh_revCochain_two_sub
import Theorems.hex_80.hex_c9.Thm_P2M_GroundTheory_ProfCoh_cochainOf_sub__0c366fc000e4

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
theorem _root_.solution (x : (cochainsComplex A).X 2) (hx : ((cochainsComplex A).d 2 3).hom x = 0) :
    ((revLC A).f 2).hom x - x = ((cochainsComplex A).d 1 2).hom (revHtpyTwoLC x) := by
  apply cochainOf_injective
  rw [cochainOf_sub', cochainOf_revLC, cochainOf_d]
  refine revCochain_two_sub (cochainOf A x) ?_
  rw [← cochainOf_d, hx]
  rfl
end GroundTheory.ProfCoh
