-- Prove2me | solution 2 for QEC.Coding.BDL26LevelTwoCode.levelTwo_graph_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:21.269556+00:00
-- url     : https://prove2.me/submissions/227277ae-5a58-47ee-ada2-15af63b112ad

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_2a.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoCode
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoCode
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26DecodingGraph BDL26QuantitativeBounds
open scoped BigOperators
theorem solution (S : OddScale) :
    level S 3 = tannerLevel (levelTwoPresentation S) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
