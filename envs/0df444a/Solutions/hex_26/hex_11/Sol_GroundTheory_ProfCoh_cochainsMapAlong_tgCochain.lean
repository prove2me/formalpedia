-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsMapAlong_tgCochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:09.83449+00:00
-- url     : https://prove2.me/submissions/75db890b-6019-4ea3-9b1f-6c1a64c95f50

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Theorems.hex_90.hex_0d.Thm_GroundTheory_ProfCoh_cochainsComplex_d_liftCochain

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
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]
variable {A N} {x : N → A} {y : G → A}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y)
    (hyc : IsLocallyConstant y) :
    ((cochainsMapAlong (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N))).f 2).hom (tgCochain hx hy hyc) =
      ((cochainsComplex A).d 1 2).hom (liftCochain A hyc) := by
  apply Subtype.ext
  funext g
  rw [cochainsComplex_d_liftCochain]
  exact hy.tgDiff_out hx (g 0) (g 1)
end GroundTheory.ProfCoh
