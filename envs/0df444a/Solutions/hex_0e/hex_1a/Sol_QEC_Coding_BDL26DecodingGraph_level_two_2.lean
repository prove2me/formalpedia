-- Prove2me | solution 2 for QEC.Coding.BDL26DecodingGraph.level_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:37:19.669572+00:00
-- url     : https://prove2.me/submissions/d406853e-f023-4aa1-864f-5850d7478d52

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
