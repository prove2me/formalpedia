-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise421.addIso_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:07:50.109838+00:00
-- url     : https://prove2.me/submissions/c2f9cfd7-efd8-4088-b41a-631c3fcc7811

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution (m : ℕ) : (addIso m 0 : ℕ) = m := by simp [addIso]
end Scott1980.Neighborhood.Exercise421
