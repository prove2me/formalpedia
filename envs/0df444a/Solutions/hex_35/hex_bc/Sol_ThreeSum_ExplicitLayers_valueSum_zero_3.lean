-- Prove2me | solution 3 for ThreeSum.ExplicitLayers.valueSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:48:10.880648+00:00
-- url     : https://prove2.me/submissions/3824441a-59dd-4e8b-987d-ef4f9a6cb064

import Definitions.hex_52.hex_fc.Def_Submission_ThreeSum_SignedLeaf
import Definitions.hex_21.hex_29.Def_Submission_ThreeSum_SparseBoxes
import Definitions.hex_55.hex_64.Def_Submission_ThreeSum_ExplicitLayers
set_option autoImplicit false
open ThreeSum ThreeSum.ExplicitLayers
open Finset ThreeSum.SubsetAddress
open scoped BigOperators
theorem solution {W : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) :
    valueSum Q weight 0 = 0 := by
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
  | (try unfold valueSum; try unfold weight; first | rfl | simp_all | ring | omega | grind | aesop)
