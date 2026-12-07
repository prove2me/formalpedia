-- Prove2me | solution 2 for QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionVertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:00:34.509921+00:00
-- url     : https://prove2.me/submissions/4206d668-1a8b-4643-b115-ed640e2b455a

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
    Fintype.card (QSubdivisionVertex baseTannerSquarePresentation
      (4 : BaseQubit) scaleFive) = 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
