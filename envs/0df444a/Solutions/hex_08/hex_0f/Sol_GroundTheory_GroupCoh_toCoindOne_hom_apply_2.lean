-- Prove2me | solution 2 for GroundTheory.GroupCoh.toCoindOne_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:21.655549+00:00
-- url     : https://prove2.me/submissions/ac14dbd1-3b99-426b-ac53-0460ce98b4c6

import Mathlib
import Definitions.hex_07.hex_73.Def_GroundTheory_TateCohomology_DeltaMap
import Definitions.hex_40.hex_2f.Def_GroundTheory_TateCohomology_CoindOne
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits groupCohomology Rep
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (A : Rep k G) (S : Subgroup G) [S.Normal]
theorem solution (a : A) (x : G) : (toCoindOne A).hom a x = A.ρ x a := by 
  rfl
