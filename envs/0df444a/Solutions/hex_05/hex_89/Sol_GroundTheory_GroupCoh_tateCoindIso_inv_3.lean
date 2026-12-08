-- Prove2me | solution 3 for GroundTheory.GroupCoh.tateCoindIso_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:12:30.302919+00:00
-- url     : https://prove2.me/submissions/c0ed9d19-2c87-4355-abd0-3f927c69aab0

import Mathlib
import Definitions.hex_49.hex_55.Def_GroundTheory_TateCohomology_CoresRes
import Definitions.hex_7d.hex_e4.Def_GroundTheory_TateCohomology_TateZeroClass
import Definitions.hex_6e.hex_f9.Def_GroundTheory_TateCohomology_ResCoresZero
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
open CategoryTheory Limits Rep groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)
variable [Fintype G] [Fintype S]
theorem solution (B : Rep.{u} k S) (n : ℤ) :
    (tateCoindIso S B n).inv = HomologicalComplex.homologyMap (tateShapiroMap S B) n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold tateCoindIso; try unfold inv; try unfold HomologicalComplex.homologyMap; first | rfl | omega | ring | norm_num | simp_all | grind)
