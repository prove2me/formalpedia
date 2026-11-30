-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise514.tag_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:15:30.648925+00:00
-- url     : https://prove2.me/submissions/548be503-7205-4c93-85a6-dc9b94a02364

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513
namespace Scott1980.Neighborhood.Exercise514
theorem _root_.solution (m : ℕ) : tag [] m = num 0 m := rfl
end Scott1980.Neighborhood.Exercise514
