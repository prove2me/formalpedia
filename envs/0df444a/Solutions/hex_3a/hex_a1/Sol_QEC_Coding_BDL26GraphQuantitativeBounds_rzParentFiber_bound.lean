-- Prove2me | solution 1 for QEC.Coding.BDL26GraphQuantitativeBounds.rzParentFiber_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T05:47:07.197205+00:00
-- url     : https://prove2.me/submissions/d7a5ac4e-ef35-4393-966a-5d5440c3d932

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Theorems.hex_c6.hex_69.Thm_QEC_Coding_BDL26GraphQuantitativeBounds_rzParentFiber_card_le
import Theorems.hex_e3.hex_3e.Thm_QEC_Coding_BDL26GraphQuantitativeBounds_rzZeroCell_card_le
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26GraphQuantitativeBounds
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26FiniteAlternatingCore BDL26RXLocalReplacement
open scoped BigOperators Classical
namespace QEC.Coding.BDL26GraphQuantitativeBounds
theorem _root_.solution (P : TannerSquarePresentation) (A : TannerSquareAdmissible P)
    (h : BoundedValence P) (S : OddScale) (u : Vertex P) :
    Fintype.card {v : Vertex (BDL26RZLocalReplacement.rzReplacementPresentation P A S) //
      rzParent P A S v = some u} ≤ localCoordinateBound S :=
  (rzParentFiber_card_le P A S u).trans (rzZeroCell_card_le P A h S u)
end QEC.Coding.BDL26GraphQuantitativeBounds
