-- Prove2me | solution 3 for QEC.Coding.BDL26FiniteCohomology.finite_left_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:46.175276+00:00
-- url     : https://prove2.me/submissions/d071f487-7bfe-4362-aa51-14ad84d01969

import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_d8.hex_a0.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26FiniteCohomology
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26AlternatingCochain
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open BDL26IndexedDecoder MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (v : H1 S n) :
    (finiteH1Equiv S n).symm (finiteH1Equiv S n v) = v := by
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
  | (try unfold finiteH1Equiv; try unfold symm; first | rfl | ring | abel | norm_num | simp_all | grind)
