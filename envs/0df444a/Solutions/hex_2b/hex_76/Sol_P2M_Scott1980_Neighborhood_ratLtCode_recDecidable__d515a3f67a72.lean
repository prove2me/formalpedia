-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_ratLtCode_recDecidable__d515a3f67a72
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:09:58.31873+00:00
-- url     : https://prove2.me/submissions/0b335e44-0671-45a7-a7e1-cda6fd01891c

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_d0.hex_83.Thm_Scott1980_Neighborhood_primrec_ratLtCode
import Theorems.hex_eb.hex_d3.Thm_Scott1980_Neighborhood_ratLtCode_le_one
import Theorems.hex_39.hex_70.Thm_Scott1980_Neighborhood_ratLtCode_eq_one_iff
import Theorems.hex_b7.hex_dd.Thm_P2M_Domain_Recursive_RecDecidable__of_paired_zero_one_char_59c0bca6a0ac
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : RecDecidable₂ (fun c1 c2 => decodeRat c1 < decodeRat c2) := by
  refine RecDecidable₂.of_paired_zero_one_char primrec_ratLtCode
    (fun t => by have := ratLtCode_le_one t; omega) (fun n m => ?_)
  exact (ratLtCode_eq_one_iff n m).symm
end Scott1980.Neighborhood
