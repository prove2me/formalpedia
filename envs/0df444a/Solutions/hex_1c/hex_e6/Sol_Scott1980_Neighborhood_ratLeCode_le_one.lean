-- Prove2me | solution 1 for Scott1980.Neighborhood.ratLeCode_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:10:24.531468+00:00
-- url     : https://prove2.me/submissions/48046658-1000-4d94-b9d0-266db9a638ae

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_ac.hex_28.Thm_Domain_Recursive_isZero_le_one


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (t : ℕ) : ratLeCode t ≤ 1 := isZero_le_one _
end Scott1980.Neighborhood
