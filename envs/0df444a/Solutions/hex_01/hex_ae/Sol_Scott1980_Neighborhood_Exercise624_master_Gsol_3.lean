-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise624.master_Gsol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:01.596489+00:00
-- url     : https://prove2.me/submissions/3cb0e01f-0f9f-4070-98ea-b8cd5bd47a0e

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
theorem solution : (Gsol Dsol Esol).sys.master = gTok GammaD GammaE := by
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
  | (try unfold Gsol; try unfold Dsol; try unfold Esol; first | rfl | ring | abel | norm_num | simp_all | grind)
