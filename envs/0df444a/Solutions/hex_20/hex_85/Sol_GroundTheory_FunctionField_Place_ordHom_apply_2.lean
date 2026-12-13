-- Prove2me | solution 2 for GroundTheory.FunctionField.Place.ordHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:21.018315+00:00
-- url     : https://prove2.me/submissions/bdafce84-5b81-4894-a870-84df777ae371

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.FunctionField
open IntermediateField
open scoped WithZero
open Polynomial
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable {k K} (v : Place k K)
variable [IsFunctionField k K]
theorem solution (x : Kˣ) : v.ordHom x = Multiplicative.ofAdd (v.ord x) := by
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
  | (try unfold v.ordHom; try unfold Multiplicative.ofAdd; try unfold v.ord; first | rfl | simp_all | ring | omega | grind | aesop)
