-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.pIter_fst_subset_GammaD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:23:30.548219+00:00
-- url     : https://prove2.me/submissions/f0206d8b-b9bc-4fe1-b98d-1e3c0c0c218f

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution (m : ℕ) : (pIter m).1 ⊆ GammaD :=
  fun _ hx => Set.mem_iUnion.mpr ⟨m, hx⟩
end Scott1980.Neighborhood.Exercise624
