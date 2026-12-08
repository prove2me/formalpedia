-- Prove2me | solution 3 for QEC.Coding.BDL26DecodingGraph.level_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:58.813401+00:00
-- url     : https://prove2.me/submissions/2a0f2306-4811-41fd-8ecc-3086b2263975

import Definitions.hex_ad.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RXLocalReplacement
import Definitions.hex_ff.hex_4c.Def_QEC_Coding_FiniteAlternatingConstruction_RZLocalReplacement
import Definitions.hex_3a.hex_7a.Def_QEC_Coding_FourDimensionalToricCode_Decoder_DirectedDistance
import Definitions.hex_06.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_DecodingGraph
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26DecodingGraph
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement
open MultiscaleDecoder
theorem solution (S : OddScale) :
    level S 2 = tannerLevel (rxState S baseState).presentation := by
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
  | (try unfold level; try unfold tannerLevel; try unfold rxState; first | rfl | ring | abel | norm_num | simp_all | grind)
