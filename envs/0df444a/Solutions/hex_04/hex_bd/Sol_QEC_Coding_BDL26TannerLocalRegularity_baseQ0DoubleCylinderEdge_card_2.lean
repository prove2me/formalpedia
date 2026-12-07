-- Prove2me | solution 2 for QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:17.497517+00:00
-- url     : https://prove2.me/submissions/aa701212-4da7-4aaa-9e31-f8d7a7c97f4a

import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26TannerLocalRegularity
open Module
open BDL26FiniteAlternatingCore
open BDL26FiniteTannerSquare
universe u
theorem solution :
    Fintype.card (QDoubleCylinderEdge baseTannerSquarePresentation
      (0 : BaseQubit) scaleFive) = 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
