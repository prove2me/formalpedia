-- Prove2me | solution 1 for Scott1980.Neighborhood.splitU_p0_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:09:39.479203+00:00
-- url     : https://prove2.me/submissions/af814e5e-7cb9-4f46-aca0-72bc721e4b6d

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Theorems.hex_85.hex_8a.Thm_Scott1980_Neighborhood_mem_decodeQPairList_firstElemCode
import Theorems.hex_88.hex_b4.Thm_Scott1980_Neighborhood_canonCode_ne_zero
import Theorems.hex_62.hex_47.Thm_Scott1980_Neighborhood_forall_lt_decodeQPairList_canonCode


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) :
    (decodeRatPair (firstElemCode (canonCode n))).1 < (decodeRatPair (firstElemCode (canonCode n))).2 :=
  forall_lt_decodeQPairList_canonCode n _
    (mem_decodeQPairList_firstElemCode (canonCode_ne_zero n))
end Scott1980.Neighborhood
