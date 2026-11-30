-- Prove2me | solution 1 for Scott1980.Neighborhood.self_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:03.563047+00:00
-- url     : https://prove2.me/submissions/7e780018-8598-460a-9593-b44921a6db5f

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution (I : Finset ℕ) (f : ℕ → Bool) : f ∈ box I f := fun _ _ => rfl
end Scott1980.Neighborhood
