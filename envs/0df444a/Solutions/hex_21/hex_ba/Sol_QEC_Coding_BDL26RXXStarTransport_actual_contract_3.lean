-- Prove2me | solution 3 for QEC.Coding.BDL26RXXStarTransport.actual_contract
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:26.662481+00:00
-- url     : https://prove2.me/submissions/0776c0bd-b4d9-4782-8171-7ac49b282730

import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
import Definitions.hex_34.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport_Geometry
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXXStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)
theorem solution : (rxData S depth i h).contract = rxContract S depth i h := by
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
  | (try unfold rxData; try unfold depth; try unfold contract; first | rfl | ring | abel | norm_num | simp_all | grind)
