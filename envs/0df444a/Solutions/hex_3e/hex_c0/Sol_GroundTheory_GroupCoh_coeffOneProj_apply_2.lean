-- Prove2me | solution 2 for GroundTheory.GroupCoh.coeffOneProj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:27:59.110813+00:00
-- url     : https://prove2.me/submissions/e40b8787-50db-4db4-8424-0952a315d45a

import Mathlib
import Definitions.hex_fc.hex_c0.Def_GroundTheory_TateCohomology_Induced
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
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
open CategoryTheory Limits Rep MonoidalCategory
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
omit [Fintype G]
theorem solution (x : MonoidAlgebra k G) :
    coeffOneProj x = MonoidAlgebra.single 1 (x.coeff 1) := by 
  rfl
