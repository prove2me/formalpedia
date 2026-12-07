-- Prove2me | solution 2 for GroundTheory.GroupCoh.ker_repNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:34.534941+00:00
-- url     : https://prove2.me/submissions/b4b33800-275a-40f5-948e-34aa1f79b3cb

import Mathlib
import Definitions.hex_48.hex_4f.Def_GroundTheory_TateCohomology_HerbrandRep
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_47.hex_7f.Def_GroundTheory_TateCohomology_HerbrandTate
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
universe u
open CategoryTheory
variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
theorem solution (A : Rep.{u} R G) :
    (repNorm A).ker = (LinearMap.ker A.ρ.norm).toAddSubgroup := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
