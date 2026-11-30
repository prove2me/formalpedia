-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise113.branchSeq_le_branch
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:28:52.213586+00:00
-- url     : https://prove2.me/submissions/168160cf-7fd6-4d86-8f4e-a15c0c2db8fb

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
import Theorems.hex_ba.hex_d3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iUnion


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise113
theorem _root_.solution (p : ℕ → Bool) (n : ℕ) : branchSeq p n ≤ branch p :=
  B.le_iUnion (branchSeq p) (branchSeq_mono p) n
end Scott1980.Neighborhood.Exercise113
