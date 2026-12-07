-- Prove2me | solution 2 for QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:38.774924+00:00
-- url     : https://prove2.me/submissions/afdab1f9-b9de-49fb-aec6-596274c7652a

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
    Fintype.card (QSubdivisionEdge baseTannerSquarePresentation
      (0 : BaseQubit) scaleFive) = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
