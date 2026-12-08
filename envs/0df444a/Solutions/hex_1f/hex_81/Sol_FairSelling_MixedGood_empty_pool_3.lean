-- Prove2me | solution 3 for FairSelling.MixedGood.empty_pool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:28.594537+00:00
-- url     : https://prove2.me/submissions/0427cc8f-ed45-488a-883a-8a0fd858bd4d

import Mathlib
import Definitions.hex_ee.hex_d2.Def_RequestProject_TPSSefxPhaseImp
import Definitions.hex_f5.hex_c7.Def_RequestProject_TPSSefxMixedExample
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.MixedGood
theorem solution : (PhaseTPS.emptyPStage (Fin 3) 2).pool = Finset.univ := by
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
  | (try unfold PhaseTPS.emptyPStage; try unfold pool; try unfold Finset.univ; first | rfl | simp_all | ring | omega | grind | aesop)
