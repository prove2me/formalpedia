-- Prove2me | solution 3 for ThreeSum.QueryCoordinates.selectedPowers_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:53.430201+00:00
-- url     : https://prove2.me/submissions/43443866-6f02-447c-98f0-eab5809d7b7a

import Definitions.hex_4f.hex_c3.Def_Submission_ThreeSum_LightWeightedEnumeration
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
import Definitions.hex_c0.hex_68.Def_Submission_ThreeSum_MaskDecode
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_4c.hex_50.Def_Submission_ThreeSum_QueryCoordinates
set_option autoImplicit false
open ThreeSum ThreeSum.QueryCoordinates
open Finset ThreeSum.SubsetAddress
open scoped BigOperators
theorem solution {W : ℕ} (Q : Finset (Fin W)) :
    selectedPowers Q 0 = [] := by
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
  | (try unfold selectedPowers; first | rfl | simp_all | ring | omega | grind | aesop)
