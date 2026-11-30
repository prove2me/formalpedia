-- Prove2me | solution 1 for GroundTheory.GroupCoh.cohTrivial_of_forall_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:46:39.642149+00:00
-- url     : https://prove2.me/submissions/d3537c3f-61b1-4333-ab36-f98e30989792

import Mathlib
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
import Definitions.hex_49.hex_55.Def_GroundTheory_TateCohomology_CoresRes
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
import Theorems.hex_03.hex_35.Thm_GroundTheory_GroupCoh_cohTrivial_of_sylow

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
open CategoryTheory Limits Rep
universe u
variable {G : Type} [Group G] [Fintype G]
namespace GroundTheory.GroupCoh
theorem _root_.solution (A : Rep ℤ G) (q : ℤ)
    (h : ∀ (S : Subgroup G) [Fintype S], IsZero (tateCohomology (res S.subtype A) q) ∧
      IsZero (tateCohomology (res S.subtype A) (q + 1))) :
    CohTrivial A := by
  classical
  refine cohTrivial_of_sylow A fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨default, q, fun {_} => h _⟩
end GroundTheory.GroupCoh
