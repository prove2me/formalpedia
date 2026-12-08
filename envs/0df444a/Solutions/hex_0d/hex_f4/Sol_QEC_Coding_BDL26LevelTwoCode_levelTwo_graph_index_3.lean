-- Prove2me | solution 3 for QEC.Coding.BDL26LevelTwoCode.levelTwo_graph_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:52.441017+00:00
-- url     : https://prove2.me/submissions/0a742edd-f958-4702-92cb-1efb521aa358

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
  | (try unfold level; try unfold tannerLevel; try unfold levelTwoPresentation; first | rfl | ring | abel | norm_num | simp_all | grind)
