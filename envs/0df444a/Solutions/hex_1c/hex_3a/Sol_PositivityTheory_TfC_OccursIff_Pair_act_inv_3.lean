-- Prove2me | solution 3 for PositivityTheory.TfC.OccursIff.Pair.act_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:06:42.066378+00:00
-- url     : https://prove2.me/submissions/81efd0ad-270f-4e05-959c-571448fe274d

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff PositivityTheory.TfC.OccursIff.Pair
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem solution (π : Representation ℂ G Y) (g : G) (z : Y) : π g (π g⁻¹ z) = z := by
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
