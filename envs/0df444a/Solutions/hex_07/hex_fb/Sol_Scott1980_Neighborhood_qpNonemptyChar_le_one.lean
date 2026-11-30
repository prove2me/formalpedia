-- Prove2me | solution 1 for Scott1980.Neighborhood.qpNonemptyChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:08.925584+00:00
-- url     : https://prove2.me/submissions/14d7da54-0df3-46a5-8f85-e8f282471f4a

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_72.hex_d2.Thm_Domain_Recursive_existsListChar_le_one


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ℕ) : qpNonemptyChar c ≤ 1 := existsListChar_le_one _ 0 c
end Scott1980.Neighborhood
