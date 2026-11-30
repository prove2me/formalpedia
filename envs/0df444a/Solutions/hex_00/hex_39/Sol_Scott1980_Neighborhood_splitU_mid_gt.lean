-- Prove2me | solution 1 for Scott1980.Neighborhood.splitU_mid_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:10:18.909435+00:00
-- url     : https://prove2.me/submissions/e63216b9-82ee-44da-9af1-c8f6f2d11b7b

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Theorems.hex_2d.hex_b8.Thm_Scott1980_Neighborhood_splitU_p0_lt
import Theorems.hex_0d.hex_db.Thm_P2M_Scott1980_Neighborhood_decodeRat_ratMidCode__52a837be0762


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) :
    (decodeRatPair (firstElemCode (canonCode n))).1 < decodeRat (splitMidCode n) := by
  show decodeRat (firstElemCode (canonCode n)).unpair.1 < decodeRat (splitMidCode n)
  unfold splitMidCode
  rw [decodeRat_ratMidCode']
  have h := splitU_p0_lt n
  unfold decodeRatPair at h
  exact left_lt_add_div_two.mpr h
end Scott1980.Neighborhood
