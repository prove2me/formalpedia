-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise421.addIso_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:53.144425+00:00
-- url     : https://prove2.me/submissions/b4cc2db6-7ded-4f54-866b-1a0cf6ed4d4d

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
theorem solution (m n : ℕ) : (addIso m (n + 1) : ℕ) = (addIso m n : ℕ) + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
