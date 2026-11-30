-- Prove2me | solution 1 for QEC.Coding.BDL26GraphQuantitativeBounds.maxDecodingGraphDegree_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T22:11:38.877976+00:00
-- url     : https://prove2.me/submissions/c2147dff-9bb0-4554-9756-420d4cc1a659

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Theorems.hex_c9.hex_3a.Thm_QEC_Coding_BDL26GraphQuantitativeBounds_decodingGraph_degree_bound

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26GraphQuantitativeBounds
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26FiniteAlternatingCore BDL26RXLocalReplacement
open scoped BigOperators Classical
open BDL26ReplacementSupport
namespace QEC.Coding.BDL26GraphQuantitativeBounds
theorem _root_.solution (S : OddScale) (depth : Nat) :
    maxDecodingGraphDegree S depth ≤ fullGraphDegreeBound S := by
  classical
  apply Finset.sup_le
  intro u _
  exact decodingGraph_degree_bound S depth u
end QEC.Coding.BDL26GraphQuantitativeBounds
