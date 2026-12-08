-- Prove2me | solution 4 for Scott1980.Neighborhood.Exercise421.addIso_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:51.114415+00:00
-- url     : https://prove2.me/submissions/519f24a7-8745-404f-a4d4-068032e7e29e

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
theorem solution (m n : ℕ) : (addIso m (n + 1) : ℕ) = (addIso m n : ℕ) + 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
