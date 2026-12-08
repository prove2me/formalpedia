-- Prove2me | solution 3 for QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:30.019761+00:00
-- url     : https://prove2.me/submissions/bbc49880-3a8f-4b13-8e5f-03e5f2eb52d5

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold BaseQubit; try unfold scaleFive; first | rfl | omega | ring | norm_num | simp_all | grind)
