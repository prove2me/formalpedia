-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise421.upSet_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:23:29.31756+00:00
-- url     : https://prove2.me/submissions/6e102547-66f5-402e-9d91-49f318070363

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution : upSet 0 = Set.univ := by
  ext k; simp [upSet]
end Scott1980.Neighborhood.Exercise421
