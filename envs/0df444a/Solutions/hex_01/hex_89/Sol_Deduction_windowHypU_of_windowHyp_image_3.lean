-- Prove2me | solution 3 for Deduction.windowHypU_of_windowHyp_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:26.472905+00:00
-- url     : https://prove2.me/submissions/69afa040-6589-4a5a-a72a-727a7d06efa1

import Definitions.hex_d9.hex_2f.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauZeroFreeCriterion
import Definitions.hex_6b.hex_aa.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_WindowHypUOfWindowHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Deduction
theorem solution (a b : ℝ) :
    Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) := by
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
  | (try unfold Real.exp; try unfold Icc; first | rfl | ring | abel | norm_num | simp_all | grind)
