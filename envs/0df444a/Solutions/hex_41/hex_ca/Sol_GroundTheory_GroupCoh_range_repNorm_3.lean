-- Prove2me | solution 3 for GroundTheory.GroupCoh.range_repNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:37.194435+00:00
-- url     : https://prove2.me/submissions/37254678-2d05-4a6e-b47a-58279f8111f0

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
    (repNorm A).range = (LinearMap.range A.ρ.norm).toAddSubgroup := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold repNorm; try unfold range; try unfold LinearMap.range; first | rfl | ring | abel | norm_num | simp_all | grind)
