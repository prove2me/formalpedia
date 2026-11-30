-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.cone_subset_cone_iff_nbhd_embStr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:19.890808+00:00
-- url     : https://prove2.me/submissions/ba2d1732-c185-4524-a1c9-6c6c5f7bd785

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_55.hex_77.Thm_Scott1980_Neighborhood_Exercise724_embStr_prefix_iff

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution (σ τ : ExampleB.Str) :
    ExampleB.cone σ ⊆ ExampleB.cone τ ↔ nbhd (embStr σ) ⊆ nbhd (embStr τ) := by
  rw [ExampleB.cone_subset_cone, nbhd_subset_iff, embStr_prefix_iff]
end Scott1980.Neighborhood.Exercise724
