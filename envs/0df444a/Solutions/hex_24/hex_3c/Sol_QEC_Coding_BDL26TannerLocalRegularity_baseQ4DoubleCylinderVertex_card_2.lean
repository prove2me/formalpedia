-- Prove2me | solution 2 for QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderVertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:03:49.609478+00:00
-- url     : https://prove2.me/submissions/4ff254a1-fabd-49af-ad82-80042b410844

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
    Fintype.card (QDoubleCylinderVertex baseTannerSquarePresentation
      (4 : BaseQubit) scaleFive) = 10 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
