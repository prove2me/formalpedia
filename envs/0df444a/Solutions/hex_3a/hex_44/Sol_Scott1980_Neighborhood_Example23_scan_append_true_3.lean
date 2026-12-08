-- Prove2me | solution 3 for Scott1980.Neighborhood.Example23.scan_append_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:38.775198+00:00
-- url     : https://prove2.me/submissions/4b8bbb8f-c737-4618-a416-7c7a64d659f6

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
theorem solution (τ : Str) : scan ([true] ++ τ) = some true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scan; try unfold true; try unfold some; first | rfl | ring | abel | norm_num | simp_all | grind)
