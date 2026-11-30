-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_decodeRat_ratMidCode__52a837be0762
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:21.516854+00:00
-- url     : https://prove2.me/submissions/18d53d7c-614a-4a47-b456-46159afde122

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_4a.hex_8f.Thm_Scott1980_Neighborhood_decodeRat_ratMidCode

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (e : ℕ) :
    decodeRat (ratMidCode e) = (decodeRat e.unpair.1 + decodeRat e.unpair.2) / 2 := by
  have h := decodeRat_ratMidCode e.unpair.1 e.unpair.2
  rwa [Nat.pair_unpair] at h
end Scott1980.Neighborhood
