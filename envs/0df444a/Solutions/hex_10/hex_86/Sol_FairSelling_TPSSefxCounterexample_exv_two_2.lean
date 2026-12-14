-- Prove2me | solution 2 for FairSelling.TPSSefxCounterexample.exv_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:16:06.304135+00:00
-- url     : https://prove2.me/submissions/67d0aa8a-7411-4d3e-9a49-7d577e313a4c

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_35.hex_7f.Def_RequestProject_TPSSefxExamples
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.TPSSefxCounterexample
theorem solution : exv 2 = 19 := by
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
  | (try unfold exv; first | rfl | ring | abel | norm_num | simp_all | grind)
