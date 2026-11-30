-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise421.addIso_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:52.823405+00:00
-- url     : https://prove2.me/submissions/8871ee42-8950-4d5d-93fe-cf351cd19c8c

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
import Theorems.hex_67.hex_fe.Thm_Scott1980_Neighborhood_Exercise421_addIso_apply

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution (m n : ℕ) : (addIso m (n + 1) : ℕ) = (addIso m n : ℕ) + 1 := by
  simp only [addIso_apply]; omega
end Scott1980.Neighborhood.Exercise421
