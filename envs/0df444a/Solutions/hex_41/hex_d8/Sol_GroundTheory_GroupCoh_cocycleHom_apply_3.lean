-- Prove2me | solution 3 for GroundTheory.GroupCoh.cocycleHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:12.259062+00:00
-- url     : https://prove2.me/submissions/489219a5-1275-49a4-abd3-3261cf9bd9a1

import Mathlib
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
import Definitions.hex_ef.hex_e3.Def_GroundTheory_TateCohomology_AugTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory groupCohomology Rep
open GroundTheory GroundTheory.GroupCoh
universe u
variable (k G : Type u) [CommRing k] [Group G]
variable {k G}
variable {A : Rep.{u} k G}
theorem solution (f : cocycles₁ A) (x : augIdeal k G) :
    (cocycleHom f).hom x = cocycleLinear f x.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cocycleHom; try unfold cocycleLinear; first | rfl | simp_all | ring | omega | grind | aesop)
