-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteCohomology.finite_left_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:37.476476+00:00
-- url     : https://prove2.me/submissions/a0ae29d2-610d-441a-87af-601d48977bb3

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
