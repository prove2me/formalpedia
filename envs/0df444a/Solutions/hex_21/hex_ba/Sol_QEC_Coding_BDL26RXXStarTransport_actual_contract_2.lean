-- Prove2me | solution 2 for QEC.Coding.BDL26RXXStarTransport.actual_contract
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:21.335436+00:00
-- url     : https://prove2.me/submissions/e6a65f2f-6146-477e-afd2-0a93884a403d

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
